import collections,time
class Stop(Exception):pass


class Unsupported(Exception):pass


class Meter:
    def __init__(self,cap,deadline):self.cap=cap;self.deadline=deadline;self.count=collections.Counter();self.paid=0
    def pay(self,k,n=1):
        if n<0:raise Unsupported('negative resource request')
        if self.paid+n>self.cap:raise Stop('paid cap')
        if time.monotonic()>=self.deadline:raise Stop('wall deadline')
        self.count[k]+=n;self.paid+=n

