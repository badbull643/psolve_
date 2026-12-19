"""Exact lexical binding and claim extraction recovered from V208 migrated.py."""
from . import base_engine as B,base_objects as O
def frozen(a,t):
    x,p=O.need(t,'task/evaluate',2)
    return B.req(a,'reduce',B.freeze_params(a,x,a.value(p)),B.declare(a,()))
def claim(a,t):return O.need(O.need(t,'task/name',1)[0],'claim',2)[0]
