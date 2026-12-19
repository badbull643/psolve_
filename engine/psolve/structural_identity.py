"""V151: bounded, exact structural interning of immutable portable data.

A local reference is not a digest, semantic equality, or permission to use
a mutable result. Portable identity is still the existing Q.digest.
"""
from dataclasses import dataclass
from fractions import Fraction
from collections import Counter
import time

class ArenaFull(ValueError):
    pass

@dataclass(frozen=True, eq=False)
class Ref:
    slot: int

class Arena:
    def __init__(self, cap=32768):
        if type(cap) is not int or cap < 0: raise ValueError('invalid arena cap')
        self.cap=cap;self._index={};self._rows=[];self.counts=Counter();self.cpu_ns=0

    def resolve(self, ref):
        if type(ref) is not Ref or type(ref.slot) is not int or not 0<=ref.slot<len(self._rows) or self._rows[ref.slot][0] is not ref:
            raise ValueError('foreign structural reference')
        return self._rows[ref.slot][1]

    def intern(self, value):
        start=time.process_time_ns();self.counts['requests']+=1
        try:return self._intern(value)
        finally:self.cpu_ns+=time.process_time_ns()-start

    def _intern(self, value):
        self.counts['visits']+=1
        t=type(value)
        if value is None:key=('none',)
        elif t in (str,int,bool):key=(t.__name__,value)
        elif t is Fraction:key=('fraction',value.numerator,value.denominator)
        elif t in (tuple,frozenset):
            children=tuple(self._intern(x) for x in value)
            if t is frozenset:children=tuple(sorted(children,key=lambda x:x.slot))
            key=(t.__name__,tuple(x.slot for x in children))
        else:raise TypeError('not immutable structural data: '+t.__name__)
        old=self._index.get(key)
        if old is not None:
            self.counts['hits']+=1;return old
        if len(self._rows)>=self.cap:
            self.counts['cutoffs']+=1;raise ArenaFull('structural arena cap')
        if t is tuple:value=tuple(self.resolve(x) for x in children)
        elif t is frozenset:value=frozenset(self.resolve(x) for x in children)
        ref=Ref(len(self._rows));self._rows.append((ref,value));self._index[key]=ref;self.counts['created']+=1
        return ref

    def report(self):
        return dict(cap=self.cap,retained=len(self._rows),counts=dict(self.counts),cpu_ns=self.cpu_ns)
