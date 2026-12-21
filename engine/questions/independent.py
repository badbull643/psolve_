"""Exact weighted independent set with optional, bounded replacement tests."""
from .coordinates import bits

MODES = ('mask','four','full','adaptive','governed')


def spec(item):
    s,mode = item['subject'], item.get('pruning','mask')
    if type(s) is not dict or set(s)!={'weights','edges'} or mode not in MODES:
        raise ValueError('need weights, edges and an exact pruning mode')
    w, edges = s['weights'],s['edges']
    if (type(w) is not list or not 1<=len(w)<=128 or type(edges) is not list
            or any(type(x) is not int or not 0<=x<=10**9 for x in w)
            or any(type(e) is not list or len(e)!=2 or e[0]==e[1]
                   or any(type(i) is not int or not 0<=i<len(w) for i in e) for e in edges)):
        raise ValueError('invalid weighted graph')
    return dict(kind='independent',subject=s,pruning=mode)


def solve(s,mode,m,*,checkpoint=None):
    w = s['weights']
    m.pay('graph_read', len(w)+len(s['edges']))
    adj = [0]*len(w)
    for i,j in s['edges']:
        adj[i] |= 1<<j
        adj[j] |= 1<<i
    future = sum(1<<i for i,x in enumerate(w) if x)
    rows = {0:(0,0)}
    generated = tests = drops = 0
    cap = 1 if mode=='governed' else 4
    limits = []
    first = 0
    saved = checkpoint.get('frontier') if checkpoint is not None else None
    if saved:
        m.pay('graph_restore',len(saved['rows']))
        first,cap = saved['next'],saved['cap']
        generated,tests,drops = saved['counts']
        limits = list(saved['limits'])
        rows = {b:(v,t) for b,v,t in saved['rows']}
        future &= ~((1<<first)-1)

    def commit(index):
        if checkpoint is not None and len(rows)<=4096:
            m.pay('graph_checkpoint',len(rows))
            checkpoint['frontier'] = dict(next=index+1,cap=cap,counts=[generated,tests,drops],
                limits=list(limits),rows=[[b,v,t] for b,(v,t) in rows.items()])

    for i in range(first,len(w)):
        price = w[i]
        if not price:
            continue
        future ^= 1<<i
        new = {}
        def keep(key,score,taken):
            nonlocal generated
            m.pay('graph_generate')
            generated += 1
            if key not in new or new[key][0]<score:
                new[key] = (score,taken)
        for blocked,(score,taken) in rows.items():
            keep(blocked & future,score,taken)
            if not blocked & (1<<i):
                keep((blocked|adj[i]) & future,score+price,taken|(1<<i))
        if mode=='governed':
            # Avoid sorting the frontier. Test only against a high scoring
            # feasible state. A miss cannot remove any other state.
            left = future.bit_count()
            m.pay('govern_decision')
            limit = int(len(new)>=16 and left>=4 and (cap or i%4==0)
                        and m.cap-m.paid>=8*len(new))
            limits.append(limit)
            rows = new
            if limit:
                start = m.paid
                m.pay('govern_leader',len(new))
                y = max(new,key=lambda b:(new[b][0],-b.bit_count()))
                score = new[y][0]
                removed = []
                for x,(v,_) in new.items():
                    if x==y:
                        continue
                    diff = y & ~x
                    cost = 1+diff.bit_count()
                    if m.paid-start+cost>2*len(new):
                        break
                    m.pay('graph_compare',cost)
                    tests += 1
                    if v+sum(w[b.bit_length()-1] for b in bits(diff))<=score:
                        removed.append(x)
                for x in removed:
                    del rows[x]
                drops += len(removed)
                # Reconsider after four layers. The forecast affects effort
                # only. All deletions use the complete replacement inequality.
                cap = int(2*min(left,4)*len(removed)>m.paid-start)
            commit(i)
            continue
        limit = dict(mask=0,full=len(new),four=4,adaptive=cap)[mode]
        limits.append(limit)
        if not limit:
            rows = new
            if mode=='adaptive':
                cap = 1  # one unpruned layer, then sample again
            commit(i)
            continue
        rows = {}
        m.pay('graph_order',len(new)*len(new).bit_length())
        leaders = []
        before = tests,drops
        for x in sorted(new,key=lambda b:(-new[b][0],b.bit_count(),b)):
            score = new[x][0]
            for y,other in leaders:
                diff = y & ~x
                m.pay('graph_compare',1+diff.bit_count())
                tests += 1
                if score+sum(w[b.bit_length()-1] for b in bits(diff)) <= other:
                    drops += 1
                    break
            else:
                rows[x] = new[x]
                if len(leaders)<limit:
                    leaders.append((x,score))
        if mode=='adaptive' and tests>before[0]:
            count,hits = tests-before[0],drops-before[1]
            cap = 1 if mode=='governed' else 4 if 4*hits>=count else 1 if 16*hits>=count else 0
        commit(i)
    value,chosen = rows[0]
    m.pay('graph_verify',len(w))
    ids = [i for i in range(len(w)) if chosen>>i & 1]
    if any(adj[i]&chosen for i in ids) or sum(w[i] for i in ids)!=value:
        raise ValueError('bad independent set')
    if checkpoint is not None:
        checkpoint.pop('frontier',None)
    return dict(value=value,chosen=ids,generated=generated,comparisons=tests,deletions=drops,caps=limits)
