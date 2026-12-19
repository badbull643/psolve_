"""CP82 follow-up. Research requests and named coordinates are B objects."""
from .b_generations import Lineage, L, U, Invalid, paths, select, fill


class Inquiry(Lineage):
    def hypotheses(self,rows):
        a,m=self.a,self.m
        atoms=self.atoms(len(rows[0]))
        if self.mode in ('frozen','passive'):
            yield from super().hypotheses(rows)
            return
        # Build a quotient of known expressions on observed rows. It is
        # recomputed on any counterexample. Never use an alias as a proof.
        reps={}
        cache=[{} for _ in rows]
        def observe(p):
            m.pay('inquiry_observe')
            try:
                v=tuple(L.run(m,p,row,c) for row,c in zip(rows,cache))
            except (Invalid,IndexError):
                return False
            if v in reps:
                return False
            reps[v]=p
            return True
        for p in atoms:
            observe(p)
        for p in reversed(self.models):
            if observe(p):
                yield p,None,None,None
        # Use named subexpressions as definitions regardless of their domain
        # of origin. Independent knobs isolate representation and abstraction.
        if self.mode!='no_names':
            for p in self.models:
                for _,node in paths(p):
                    if observe(node):
                        yield node,None,None,None
        features=list(reps.values())
        if self.mode not in ('names','supplied'):
            # Infer a cheap research objective: change a constant or variable
            # in the best-supported prior theories before rebuilding them.
            for r in self.bids():
                if r is self.root:
                    continue
                for p in reversed(self.models):
                    sites=select(a,m,r,p)
                    if not sites:
                        continue
                    for x in atoms:
                        start=m.paid
                        try:
                            yield fill(a,m,p,sites,x),r,p,x
                        finally:
                            self.cost[r]+=m.paid-start
        # Named coordinates are first-class terminals in the same grammar.
        yield from ((p,None,None,None) for p,_ in L.closure(a,m,features,rows))

    def order(self,tables):
        """Pick an inquiry using structural similarity on the observed prefix."""
        a,m=self.a,self.m
        options=[]
        for i,t in enumerate(tables):
            matches=0
            for p in self.models:
                for row in t['train'][:2]:
                    try:
                        matches+=int(L.run(m,p,row[:-1])==row[-1])
                    except (Invalid,IndexError):
                        pass
            options.append(a.call('research/objective',a.atom(i),a.atom(matches)))
        m.pay('inquiry_rank',len(options)*len(options).bit_length())
        if self.mode in ('fifo','frozen','passive'):
            return options[0]
        return max(options,key=lambda j:j.args[1].atom)

    def inspect(self,program,probes):
        """Choose a missing prediction first. Never query a held-out label."""
        m,a=self.m,self.a
        candidates=[]
        for pt in probes:
            try:
                v=L.run(m,program,pt)
                priority=int(not L.E.integer_literal(v))
            except Invalid:
                priority=2
            candidates.append(a.call('research/experiment',a.datum(pt),a.atom(priority)))
        m.pay('inquiry_prioritize',len(candidates))
        return max(candidates,key=lambda z:z.args[1].atom)
