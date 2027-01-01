#!/usr/bin/env python3
"""Small 120-position Schreier-graph witnesses, separately from 29,160 states."""
from collections import deque
R=(0,1,5,2,3,4); U=(1,2,3,0,4,5)
def c(a,b):return tuple(b[i] for i in a)
moves=[R,U,c(c(R,R),R),c(c(U,U),U)]
I=tuple(range(6));q=deque([I]);w={I:[]}
while q:
    p=q.popleft()
    for m,g in enumerate(moves):
        t=c(p,g)
        if t not in w: w[t]=w[p]+[m];q.append(t)
assert len(w)==120
print('import RubikRU.Geometry\nnamespace RubikRU\n')
print('def posWords : Array (List (Fin 6)) := #[\n  '+',\n  '.join(str(w[p]) for p in sorted(w))+'\n]')
print('end RubikRU')
