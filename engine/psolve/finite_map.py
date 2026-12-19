class FrozenMap:
    """An immutable function from a finite domain: f[a] gives the value at a."""
    __slots__ = ('_d', '_h')
    def __init__(self, pairs): self._d = dict(pairs); self._h = None
    def __getitem__(self, a): return self._d[a]
    def __iter__(self): return iter(self._d)
    def __len__(self): return len(self._d)
    def items(self): return self._d.items()
    def keys(self): return self._d.keys()
    def values(self): return self._d.values()
    def __eq__(self, o): return isinstance(o, FrozenMap) and self._d == o._d
    def __hash__(self):
        if self._h is None: self._h = hash(frozenset(self._d.items()))
        return self._h
    def __repr__(self): return 'FrozenMap(%r)' % self._d
