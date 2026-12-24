/* Bottom-up enumeration of B3 programs, cheapest first, with observational-equivalence pruning.

   The meanings are those of engine/genesis/b3.py (the reference). This file only searches: whatever it returns is
   run again by b3.run before anything accepts it, so an error here can lose a solution but cannot admit a wrong one.

   Input (stdin, whitespace separated):
     nops  op-code op-cost ...          the operations allowed, with their costs (codes below)
     nlib  arity cost body ...          library operations: arity, cost, body as a prefix program
     nconst  value ...                  constants (ints; booleans as B0/B1)
     ninputs nexamples                  then each example: its inputs and its target, as values
     nx  value ...                      sample arguments for functions
     maxcost  budget
   Values are written as: I<n> (integer), Q<n>/<d> (rational), B0/B1, T<k> v1 ... vk (tuple).
   Programs as prefix tokens: in<i>, x, acc, k<i> (constant i), op names, L<j> (library j) followed by arguments.

   Output: FOUND <cost> <prefix program> | NONE <tried>
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef long long ll;
enum { T_INT, T_BOOL, T_TUP, T_UNDEF };
typedef struct { unsigned char t; ll n, d; int len, off; } Val;  /* int: n/d; bool: n; tuple: len, off */

/* value pool: tuples' children */
static Val *pool; static long long npool, cappool;
static long long committed;
static Val *push_elems(int k) {
    if (npool + k > cappool) { cappool = (cappool + k) * 2; pool = realloc(pool, cappool * sizeof(Val)); if (!pool) { fprintf(stderr, "oom\n"); exit(2); } }
    Val *p = pool + npool; npool += k; return p;
}

/* ops */
enum { ADD, SUB, MUL, DIV, EQ, NE, LT, LE, AND, OR, NOT, PAIR, PUSH, JOIN, CHILD, SIZE, DROP, RESTRICT, MAP,
       SUBST, REVERSE, PERMUTE, SAME, CHOOSE, RANGE, GROUP, ITERATE, UNTIL, FOLD, NOPS,
       IN = 100, X, ACC, K, LIB };
static const char *NAMES[NOPS] = {"add","sub","mul","div","eq","ne","lt","le","and","or","not","pair","push","join",
    "child","size","drop","restrict","map","substitute","reverse","permute","same","choose","range","group",
    "iterate","until","fold"};
/* argument kinds: N number, B bool, T tuple, A any, F function of x, P predicate of x, G function of acc, x */
static const char *SIG[NOPS] = {"NN","NN","NN","NN","NN","NN","NN","NN","BB","BB","B","AA","TA","TT","TN","T","TN",
    "PT","FT","TAA","T","TT","AA","BAA","N","FT","FAN","PFA","GAT"};
static int HIGHER[NOPS];

typedef struct { int op, a[3], n, arg; int cost; } Node;   /* arg: input index, constant index or library index */
static Node *nodes; static int nnodes, capnodes;
static int new_node(int op, int n, int *a, int arg, int cost) {
    if (nnodes == capnodes) { capnodes = capnodes ? capnodes * 2 : 1 << 16; nodes = realloc(nodes, capnodes * sizeof(Node)); }
    Node *x = nodes + nnodes; x->op = op; x->n = n; x->arg = arg; x->cost = cost;
    for (int i = 0; i < n; i++) x->a[i] = a[i];
    return nnodes++;
}

/* library */
#define MAXLIB 64
static int nlib, lib_arity[MAXLIB], lib_cost[MAXLIB], lib_body[MAXLIB];
/* constants */
static int nconst; static Val consts[16];
/* examples */
static int nin, nex; static Val inputs[64][8]; static Val targets[64];
static int nxs; static Val xs[32];
static int op_cost[NOPS], op_on[NOPS];
static long long budget, tried, steps_left;
static const ll CAP = 1000000000000000000LL;

static ll gcdll(ll a, ll b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { ll t = a % b; a = b; b = t; } return a; }
static Val U(void) { Val v; v.t = T_UNDEF; return v; }
static Val I(ll n) { Val v; v.t = T_INT; v.n = n; v.d = 1; return v; }
static Val Bv(int b) { Val v; v.t = T_BOOL; v.n = b != 0; v.d = 1; return v; }
static Val R(__int128 n, __int128 d) {
    if (d == 0) return U();
    if (d < 0) { n = -n; d = -d; }
    __int128 a = n < 0 ? -n : n, b = d;
    while (b) { __int128 t = a % b; a = b; b = t; }
    if (a > 1) { n /= a; d /= a; }
    if (n > CAP || n < -CAP || d > CAP) return U();
    Val v; v.t = T_INT; v.n = (ll)n; v.d = (ll)d; return v;
}
static int eqv(Val a, Val b) {
    if (a.t != b.t) return 0;
    if (a.t == T_INT) return a.n == b.n && a.d == b.d;
    if (a.t == T_BOOL) return a.n == b.n;
    if (a.t == T_TUP) {
        if (a.len != b.len) return 0;
        for (int i = 0; i < a.len; i++) if (!eqv(pool[a.off + i], pool[b.off + i])) return 0;
        return 1;
    }
    return 1;
}
static unsigned long long hv(Val a) {
    unsigned long long h = 1469598103934665603ULL ^ a.t;
    if (a.t == T_INT || a.t == T_BOOL) { h = (h ^ (unsigned long long)a.n) * 1099511628211ULL; h = (h ^ (unsigned long long)a.d) * 1099511628211ULL; }
    else if (a.t == T_TUP) { h = (h ^ a.len) * 1099511628211ULL; for (int i = 0; i < a.len; i++) h = (h ^ hv(pool[a.off + i])) * 1099511628211ULL; }
    return h;
}
static Val mktup(int k, Val *src) { Val v; v.t = T_TUP; v.len = k; Val *p = push_elems(k); v.off = (int)(p - pool); memcpy(p, src, k * sizeof(Val)); return v; }

static int pay(long long n) { steps_left -= n; return steps_left >= 0; }

/* evaluate node with environment */
typedef struct { Val *in; Val x, acc; int hasx, hasacc; } Env;
static Val eval(int id, Env *e);

static Val apply1(int op, Val *a) {   /* first-order operations on computed arguments */
    if (!pay(1)) return U();
    for (int i = 0; i < (int)strlen(SIG[op]); i++) if (a[i].t == T_UNDEF) return U();
    switch (op) {
    case ADD: case SUB: case MUL: case DIV: {
        if (a[0].t != T_INT || a[1].t != T_INT) return U();
        __int128 n1 = a[0].n, d1 = a[0].d, n2 = a[1].n, d2 = a[1].d;
        if (op == ADD) return R(n1 * d2 + n2 * d1, d1 * d2);
        if (op == SUB) return R(n1 * d2 - n2 * d1, d1 * d2);
        if (op == MUL) return R(n1 * n2, d1 * d2);
        if (n2 == 0) return U();
        return R(n1 * d2, d1 * n2);
    }
    case EQ: case NE: case LT: case LE: {
        if (a[0].t != T_INT || a[1].t != T_INT) return U();
        __int128 l = (__int128)a[0].n * a[1].d, r = (__int128)a[1].n * a[0].d;
        int v = op == EQ ? l == r : op == NE ? l != r : op == LT ? l < r : l <= r;
        return Bv(v);
    }
    case AND: if (a[0].t != T_BOOL || a[1].t != T_BOOL) return U(); return Bv(a[0].n && a[1].n);
    case OR: if (a[0].t != T_BOOL || a[1].t != T_BOOL) return U(); return Bv(a[0].n || a[1].n);
    case NOT: if (a[0].t != T_BOOL) return U(); return Bv(!a[0].n);
    case PAIR: return mktup(2, a);
    case PUSH: { if (a[0].t != T_TUP || a[0].len > 512) return U(); pay(a[0].len); Val buf[513]; memcpy(buf, pool + a[0].off, a[0].len * sizeof(Val)); buf[a[0].len] = a[1]; return mktup(a[0].len + 1, buf); }
    case JOIN: { if (a[0].t != T_TUP || a[1].t != T_TUP || a[0].len + a[1].len > 512) return U(); pay(a[0].len + a[1].len);
        Val buf[512]; memcpy(buf, pool + a[0].off, a[0].len * sizeof(Val)); memcpy(buf + a[0].len, pool + a[1].off, a[1].len * sizeof(Val)); return mktup(a[0].len + a[1].len, buf); }
    case CHILD: { if (a[0].t != T_TUP || a[1].t != T_INT || a[1].d != 1 || a[1].n < 0 || a[1].n >= a[0].len) return U(); return pool[a[0].off + a[1].n]; }
    case SIZE: if (a[0].t != T_TUP) return U(); return I(a[0].len);
    case DROP: { if (a[0].t != T_TUP || a[1].t != T_INT || a[1].d != 1 || a[1].n < 0 || a[1].n >= a[0].len || a[0].len > 512) return U();
        pay(a[0].len); Val buf[512]; int k = 0; for (int i = 0; i < a[0].len; i++) if (i != a[1].n) buf[k++] = pool[a[0].off + i]; return mktup(k, buf); }
    case SUBST: { if (a[0].t != T_TUP || a[0].len > 512) return U(); pay(a[0].len); Val buf[512];
        for (int i = 0; i < a[0].len; i++) buf[i] = eqv(pool[a[0].off + i], a[1]) ? a[2] : pool[a[0].off + i]; return mktup(a[0].len, buf); }
    case REVERSE: { if (a[0].t != T_TUP || a[0].len > 512) return U(); pay(a[0].len); Val buf[512];
        for (int i = 0; i < a[0].len; i++) buf[i] = pool[a[0].off + a[0].len - 1 - i]; return mktup(a[0].len, buf); }
    case PERMUTE: { if (a[0].t != T_TUP || a[1].t != T_TUP || a[0].len != a[1].len || a[0].len > 512) return U();
        int n = a[0].len; char seen[512] = {0}; Val buf[512];
        for (int i = 0; i < n; i++) { Val o = pool[a[1].off + i]; if (o.t != T_INT || o.d != 1 || o.n < 0 || o.n >= n || seen[o.n]) return U(); seen[o.n] = 1; buf[i] = pool[a[0].off + o.n]; }
        return mktup(n, buf); }
    case SAME: return Bv(eqv(a[0], a[1]));
    case CHOOSE: if (a[0].t != T_BOOL) return U(); return a[0].n ? a[1] : a[2];
    case RANGE: { if (a[0].t != T_INT || a[0].d != 1 || a[0].n < 0 || a[0].n > 512) return U(); pay(a[0].n);
        Val buf[512]; for (int i = 0; i < a[0].n; i++) buf[i] = I(i); return mktup((int)a[0].n, buf); }
    }
    return U();
}

static Val eval_fn(int f, Env *e, Val x, Val acc, int hasacc) {
    Env e2 = *e; e2.x = x; e2.hasx = 1; e2.acc = acc; e2.hasacc = hasacc; return eval(f, &e2);
}

static Val eval(int id, Env *e) {
    if (!pay(1)) return U();
    Node *nd = nodes + id;
    switch (nd->op) {
    case IN: return e->in[nd->arg];
    case X: return e->hasx ? e->x : U();
    case ACC: return e->hasacc ? e->acc : U();
    case K: return consts[nd->arg];
    case LIB: {
        Val args[8];
        for (int i = 0; i < nd->n; i++) { args[i] = eval(nd->a[i], e); if (args[i].t == T_UNDEF) return U(); }
        Env e2; e2.in = args; e2.hasx = 0; e2.hasacc = 0; return eval(lib_body[nd->arg], &e2);
    }
    }
    int op = nd->op;
    if (!HIGHER[op]) {
        Val a[3];
        for (int i = 0; i < nd->n; i++) { a[i] = eval(nd->a[i], e); if (a[i].t == T_UNDEF) return U(); }
        return apply1(op, a);
    }
    Val buf[512];
    switch (op) {
    case RESTRICT: case MAP: case GROUP: {
        Val t = eval(nd->a[1], e); if (t.t != T_TUP || t.len > 512) return U();
        int k = 0;
        if (op == GROUP) {
            Val keys[512]; int counts[512]; int first[512]; int ng = 0; Val ks[512];
            for (int i = 0; i < t.len; i++) { ks[i] = eval_fn(nd->a[0], e, pool[t.off + i], U(), 0); if (ks[i].t == T_UNDEF) return U();
                int g; for (g = 0; g < ng; g++) if (eqv(keys[g], ks[i])) break;
                if (g == ng) { keys[ng] = ks[i]; counts[ng] = 0; first[ng] = i; ng++; } counts[g]++; }
            Val groups[512];
            for (int g = 0; g < ng; g++) { int m = 0; for (int i = 0; i < t.len; i++) if (eqv(ks[i], keys[g])) buf[m++] = pool[t.off + i]; groups[g] = mktup(m, buf); }
            (void)counts; (void)first;
            return mktup(ng, groups);
        }
        for (int i = 0; i < t.len; i++) {
            Val c = pool[t.off + i];
            Val r = eval_fn(nd->a[0], e, c, U(), 0); if (r.t == T_UNDEF) return U();
            if (op == MAP) buf[k++] = r;
            else { if (r.t != T_BOOL) return U(); if (r.n) buf[k++] = c; }
        }
        return mktup(k, buf);
    }
    case ITERATE: {
        Val v = eval(nd->a[1], e), n = eval(nd->a[2], e);
        if (v.t == T_UNDEF || n.t != T_INT || n.d != 1 || n.n < 0) return U();
        for (ll i = 0; i < n.n; i++) { v = eval_fn(nd->a[0], e, v, U(), 0); if (v.t == T_UNDEF) return U(); }
        return v;
    }
    case UNTIL: {
        Val v = eval(nd->a[2], e); if (v.t == T_UNDEF) return U();
        for (;;) { Val c = eval_fn(nd->a[0], e, v, U(), 0); if (c.t != T_BOOL) return U(); if (!c.n) return v;
            v = eval_fn(nd->a[1], e, v, U(), 0); if (v.t == T_UNDEF) return U(); }
    }
    case FOLD: {
        Val v = eval(nd->a[1], e), t = eval(nd->a[2], e);
        if (v.t == T_UNDEF || t.t != T_TUP) return U();
        for (int i = 0; i < t.len; i++) { v = eval_fn(nd->a[0], e, pool[t.off + i], v, 1); if (v.t == T_UNDEF) return U(); }
        return v;
    }
    }
    return U();
}

/* banks: per context, kept programs by cost with their value vectors */
typedef struct { int node; int cost; int kind; int hasx, hasacc; long long vals; } Item;   /* vals: index into vstore */
typedef struct { Item *items; int n, cap; int *bycost_start[64]; int npts; Val *pts_in[2048]; Val pts_x[2048], pts_acc[2048]; int hasacc;
                 unsigned long long *ht; int htcap, htn; } Bank;
static Val *vstore; static long long nv, capv;
static long long vstore_push(Val *v, int k) {
    if (nv + k > capv) { capv = (capv + k) * 2; vstore = realloc(vstore, capv * sizeof(Val)); if (!vstore) { fprintf(stderr, "oom v\n"); exit(2); } }
    memcpy(vstore + nv, v, k * sizeof(Val)); nv += k; return nv - k;
}
static int kind_of(Val *v, int k) {
    int t = v[0].t; for (int i = 1; i < k; i++) if (v[i].t != t) return 3; return t;   /* 0 int, 1 bool, 2 tup, 3 mixed */
}
static unsigned long long hvec(Val *v, int k) { unsigned long long h = 1469598103934665603ULL; for (int i = 0; i < k; i++) h = (h ^ hv(v[i])) * 1099511628211ULL; return h ? h : 1; }

/* the hash table holds (hash, item index+1) pairs; equality is checked on collision */
static int bank_find_or_add(Bank *b, Val *v, int item_if_new, unsigned long long h) {
    if (b->htn * 2 >= b->htcap) {
        int nc = b->htcap ? b->htcap * 2 : 1 << 16; unsigned long long *nt = calloc((size_t)nc * 2, sizeof(unsigned long long));
        for (int i = 0; i < b->htcap; i++) if (b->ht[2 * i]) { unsigned long long hh = b->ht[2 * i]; int j = hh % nc; while (nt[2 * j]) j = (j + 1) % nc; nt[2 * j] = hh; nt[2 * j + 1] = b->ht[2 * i + 1]; }
        free(b->ht); b->ht = nt; b->htcap = nc;
    }
    int j = h % b->htcap;
    while (b->ht[2 * j]) {
        if (b->ht[2 * j] == h) { Item *it = b->items + (b->ht[2 * j + 1] - 1); int same = 1;
            for (int i = 0; i < b->npts; i++) if (!eqv(vstore[it->vals + i], v[i])) { same = 0; break; }
            if (same) return 0; }
        j = (j + 1) % b->htcap;
    }
    b->ht[2 * j] = h; b->ht[2 * j + 1] = item_if_new + 1; b->htn++; return 1;
}

static Bank fx, fa;
static int maxcost;
#define FOLD_MAX 5
static int cost_lo[64], cost_hi[64];           /* item index ranges per cost, for each bank (filled per bank) */
static int fx_lo[64], fx_hi[64], fa_lo[64], fa_hi[64];

/* free occurrences only: the function arguments of higher-order operations (F, P, G) bind x and acc */
static int mentions(int id, int op) {
    Node *n = nodes + id; if (n->op == op) return 1;
    if (n->op == IN || n->op == X || n->op == ACC || n->op == K) return 0;
    for (int i = 0; i < n->n; i++) {
        if (n->op < NOPS) { char s = SIG[n->op][i]; if (s == 'F' || s == 'P' || s == 'G') continue; }
        if (mentions(n->a[i], op)) return 1;
    }
    return 0;
}

static void print_prog(int id) {
    Node *n = nodes + id;
    switch (n->op) {
    case IN: printf(" in%d", n->arg); return;
    case X: printf(" x"); return;
    case ACC: printf(" acc"); return;
    case K: printf(" k%d", n->arg); return;
    case LIB: printf(" L%d", n->arg); break;
    default: printf(" %s", NAMES[n->op]);
    }
    for (int i = 0; i < n->n; i++) print_prog(n->a[i]);
}

/* try one candidate node in a bank: evaluate on every point, keep it if new; report a solution */
static int target_hit;
static Bank *pbank[3]; static int pidx[3]; static int nparts;   /* the kept arguments of a first-order candidate */
static long long work_done;                     /* evaluation steps, over all candidates */
static int try_node(Bank *b, int id, int cost, int is_fx) {
    tried++;
    if (work_done > budget) return -1;
    long long mark = npool;
    Val v[2048];
    int op = nodes[id].op;
    if (nparts >= 0 && op < NOPS && !HIGHER[op]) {
        /* first-order: the values follow from the arguments' stored values */
        Val a[3];
        for (int i = 0; i < b->npts; i++) {
            steps_left = 600;
            for (int j = 0; j < nparts; j++) a[j] = vstore[pbank[j]->items[pidx[j]].vals + i];
            v[i] = apply1(op, a);
            work_done += 600 - steps_left;
            if (v[i].t == T_UNDEF) { npool = mark; return 0; }
        }
    } else
    for (int i = 0; i < b->npts; i++) {
        steps_left = 600;
        Env e; e.in = b->pts_in[i]; e.x = b->pts_x[i]; e.hasx = 1; e.acc = b->pts_acc[i]; e.hasacc = b->hasacc;
        v[i] = eval(id, &e);
        work_done += 600 - steps_left;
        if (v[i].t == T_UNDEF) { npool = mark; return 0; }
    }
    unsigned long long h = hvec(v, b->npts);
    if (is_fx && !mentions(id, X)) {
        int ok = 1;
        for (int i = 0; i < b->npts && ok; i++) if (!eqv(v[i], targets[i / nxs])) ok = 0;
        if (ok) { printf("FOUND %d", cost); print_prog(id); printf("\n"); return 1; }
    }
    /* Programs of the largest cost are never arguments of anything: test them, keep none. Fold bodies are kept only
       up to cost FOLD_MAX, the context with the most trial points. */
    if (cost >= maxcost || (!is_fx && cost > FOLD_MAX)) { npool = mark; return 0; }
    if (b->n == b->cap) { b->cap = b->cap ? b->cap * 2 : 4096; b->items = realloc(b->items, b->cap * sizeof(Item)); }
    if (!bank_find_or_add(b, v, b->n, h)) { npool = mark; return 0; }
    Item *it = b->items + b->n++;
    it->node = id; it->cost = cost; it->kind = kind_of(v, b->npts); it->hasx = mentions(id, X); it->hasacc = mentions(id, ACC);
    it->vals = vstore_push(v, b->npts);
    return 0;
}

static int arg_ok(Item *it, char s) {
    switch (s) {
    case 'N': return it->kind == T_INT && it->hasacc == 0;
    case 'B': return it->kind == T_BOOL && it->hasacc == 0;
    case 'T': return it->kind == T_TUP && it->hasacc == 0;
    case 'A': return it->hasacc == 0;
    }
    return 0;
}

/* enumerate the argument tuples of an operation with the given argument costs */
static int cur_op, cur_n, cur_cost, cur_isfx, cur_lib; static char cur_sig[4]; static int chosen[4]; static Bank *cur_bank;
static int rec_args(int i, int *costs) {
    if (i == cur_n) {
        nparts = (cur_lib < 0 && !HIGHER[cur_op]) ? cur_n : -1;
        int id = new_node(cur_lib >= 0 ? LIB : cur_op, cur_n, chosen, cur_lib >= 0 ? cur_lib : 0, cur_cost);
        int r = try_node(cur_bank, id, cur_cost, cur_isfx);
        if (r == 0 && cur_bank->n && cur_bank->items[cur_bank->n - 1].node == id) return 0;
        nnodes--;                                   /* not kept: reuse the node slot */
        if (r != 0) nnodes++;
        return r;
    }
    char s = cur_sig[i]; int c = costs[i];
    Bank *src; int lo, hi;
    if (s == 'F' || s == 'P') { src = &fx; lo = fx_lo[c]; hi = fx_hi[c]; }
    else if (s == 'G') { src = &fa; lo = fa_lo[c]; hi = fa_hi[c]; }
    else { src = cur_bank; lo = cur_isfx ? fx_lo[c] : fa_lo[c]; hi = cur_isfx ? fx_hi[c] : fa_hi[c]; }
    for (int j = lo; j < hi; j++) {
        Item *it = src->items + j;
        if (s == 'F' && !(it->hasx && !it->hasacc)) continue;
        if (s == 'P' && !(it->hasx && !it->hasacc && it->kind == T_BOOL)) continue;
        if (s == 'G' && !(it->hasx && it->hasacc)) continue;
        if (s != 'F' && s != 'P' && s != 'G') {
            if (cur_isfx && !arg_ok(it, s)) continue;
            if (!cur_isfx && !(s == 'A' || (s == 'N' && it->kind == T_INT) || (s == 'B' && it->kind == T_BOOL) || (s == 'T' && it->kind == T_TUP))) continue;
        }
        chosen[i] = it->node; pbank[i] = src; pidx[i] = j;
        int r = rec_args(i + 1, costs);
        if (r) return r;
    }
    return 0;
}
static int rec_split(int i, int left, int *costs) {
    if (i == cur_n - 1) { if (left < 1) return 0; costs[i] = left; return rec_args(0, costs); }
    for (int c = 1; c <= left - (cur_n - 1 - i); c++) { costs[i] = c; int r = rec_split(i + 1, left - c, costs); if (r) return r; }
    return 0;
}

static int fill(Bank *b, int cost, int isfx) {
    cur_bank = b; cur_isfx = isfx; cur_cost = cost;
    if (cost == 1) {
        nparts = -1;
        for (int i = 0; i < nin; i++) { int id = new_node(IN, 0, NULL, i, 1); if (try_node(b, id, 1, isfx) == 1) return 1; }
        for (int i = 0; i < nconst; i++) { int id = new_node(K, 0, NULL, i, 1); if (try_node(b, id, 1, isfx) == 1) return 1; }
        int id = new_node(X, 0, NULL, 0, 1); if (try_node(b, id, 1, isfx) == 1) return 1;
        if (!isfx) { id = new_node(ACC, 0, NULL, 0, 1); try_node(b, id, 1, isfx); }
        return 0;
    }
    int costs[4];
    for (int op = 0; op < NOPS; op++) {
        if (!op_on[op]) continue;
        cur_op = op; cur_lib = -1; cur_n = (int)strlen(SIG[op]); memcpy(cur_sig, SIG[op], cur_n);
        int left = cost - op_cost[op];
        if (left < cur_n) continue;
        int r = rec_split(0, left, costs); if (r) return r;
    }
    for (int l = 0; l < nlib; l++) {
        cur_op = 0; cur_lib = l; cur_n = lib_arity[l]; memset(cur_sig, 'A', cur_n);
        int left = cost - lib_cost[l];
        if (left < cur_n) continue;
        int r = rec_split(0, left, costs); if (r) return r;
    }
    return 0;
}

/* parsing */
static Val read_val(void) {
    char tok[64]; if (scanf("%63s", tok) != 1) exit(3);
    if (tok[0] == 'I') return I(atoll(tok + 1));
    if (tok[0] == 'Q') { ll n, d; sscanf(tok + 1, "%lld/%lld", &n, &d); return R(n, d); }
    if (tok[0] == 'B') return Bv(tok[1] == '1');
    if (tok[0] == 'T') { int k = atoi(tok + 1); Val buf[512]; for (int i = 0; i < k; i++) buf[i] = read_val(); return mktup(k, buf); }
    exit(4);
}
static int read_prog(void) {
    char tok[64]; if (scanf("%63s", tok) != 1) exit(5);
    if (!strncmp(tok, "in", 2)) return new_node(IN, 0, NULL, atoi(tok + 2), 1);
    if (!strcmp(tok, "x")) return new_node(X, 0, NULL, 0, 1);
    if (!strcmp(tok, "acc")) return new_node(ACC, 0, NULL, 0, 1);
    if (tok[0] == 'k') return new_node(K, 0, NULL, atoi(tok + 1), 1);
    if (tok[0] == 'L') { int l = atoi(tok + 1); int a[8]; for (int i = 0; i < lib_arity[l]; i++) a[i] = read_prog(); return new_node(LIB, lib_arity[l], a, l, 1); }
    for (int op = 0; op < NOPS; op++) if (!strcmp(tok, NAMES[op])) { int n = (int)strlen(SIG[op]); int a[3]; for (int i = 0; i < n; i++) a[i] = read_prog(); return new_node(op, n, a, 0, 1); }
    exit(6);
}

int main(void) {
    HIGHER[RESTRICT] = HIGHER[MAP] = HIGHER[GROUP] = HIGHER[ITERATE] = HIGHER[UNTIL] = HIGHER[FOLD] = 1;
    int n; if (scanf("%d", &n) != 1) return 3;
    for (int i = 0; i < n; i++) { int op, c; scanf("%d %d", &op, &c); op_on[op] = 1; op_cost[op] = c; }
    scanf("%d", &nlib);
    for (int l = 0; l < nlib; l++) { scanf("%d %d", &lib_arity[l], &lib_cost[l]); lib_body[l] = read_prog(); }
    scanf("%d", &nconst); for (int i = 0; i < nconst; i++) consts[i] = read_val();
    scanf("%d %d", &nin, &nex);
    for (int e = 0; e < nex; e++) { for (int i = 0; i < nin; i++) inputs[e][i] = read_val(); targets[e] = read_val(); }
    scanf("%d", &nxs); for (int i = 0; i < nxs; i++) xs[i] = read_val();
    scanf("%d %lld", &maxcost, &budget);
    /* points: fx = example x sample x; fa = example x 5 x x 5 acc */
    fx.npts = 0; fx.hasacc = 0;
    for (int e = 0; e < nex; e++) for (int i = 0; i < nxs; i++) { fx.pts_in[fx.npts] = inputs[e]; fx.pts_x[fx.npts] = xs[i]; fx.pts_acc[fx.npts] = U(); fx.npts++; }
    fa.npts = 0; fa.hasacc = 1;
    int na = nxs < 4 ? nxs : 4;
    for (int e = 0; e < nex; e++) for (int i = 0; i < na; i++) for (int j = 0; j < na; j++) { fa.pts_in[fa.npts] = inputs[e]; fa.pts_x[fa.npts] = xs[i]; fa.pts_acc[fa.npts] = xs[j]; fa.npts++; }
    committed = npool;
    for (int c = 1; c <= maxcost; c++) {
        fa_lo[c] = fa.n; int r = fill(&fa, c, 0); fa_hi[c] = fa.n;
        if (r < 0) break;
        fx_lo[c] = fx.n; r = fill(&fx, c, 1); fx_hi[c] = fx.n;
        if (r == 1) { fprintf(stderr, "tried %lld work %lld kept %d %d\n", tried, work_done, fx.n, fa.n); return 0; }
        if (r < 0) break;
        fprintf(stderr, "cost %d tried %lld work %lld kept %d %d\n", c, tried, work_done, fx.n, fa.n);
    }
    printf("NONE %lld %lld\n", tried, work_done);
    return 0;
}
