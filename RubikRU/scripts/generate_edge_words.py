#!/usr/bin/env python3
from collections import deque
R=(1,2,3,0,4,5,6)
U=(4,1,2,3,5,6,0)
def comp(a,b):return tuple(b[i] for i in a)
moves=[R,U,comp(comp(R,R),R),comp(comp(U,U),U)]
I=tuple(range(7));w={I:[]};q=deque([I])
while q:
 p=q.popleft()
 for i,m in enumerate(moves):
  t=comp(p,m)
  if t not in w:w[t]=w[p]+[i];q.append(t)
assert len(w)==5040
words=[]
for i in range(6):
 p=list(I);p[i],p[i+1]=p[i+1],p[i]
 words.append(w[tuple(p)])
print('import RubikRU.Geometry\nnamespace RubikRU\n')
print('def adjWords : Fin 6 → List (Fin 6) := !['+', '.join(str(x) for x in words)+']')
print('end RubikRU')
D=[0,0,1,1]*3;g=[0,1,1,0];inv=[2,3,0,1]
W=D+[inv[m] for m in reversed(g)]+D+g
p=I
for m in W:p=comp(p,moves[m])
assert p==(0,5,2,1,4,3,6)
