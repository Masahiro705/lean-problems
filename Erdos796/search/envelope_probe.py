"""Exploratory exact comparison; no Lean certification of the branch search yet."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm, isqrt
from statistics import median
from time import perf_counter, process_time
import json

def primes(J):
    return [p for p in range(2,J+1) if all(p%d for d in range(2,isqrt(p)+1))]
def elements(mask): return tuple(i+1 for i in range(mask.bit_length()) if mask>>i&1)
@lru_cache(None)
def compat(a,b):
    cnt={}
    for x in elements(a):
        for y in elements(b):
            z=x*y
            cnt[z]=cnt.get(z,0)+1
            if cnt[z]>2:return False
    return True

def baseline(J):
    """Cartesian product, exactly the old reference domain (including empty)."""
    compat.cache_clear()
    S=lcm(*range(1,J+2)); pp=primes(J)
    weights=[S//j-S//(j+1) for j in range(1,J+1)]
    weights[-1]+=S//(J+1)
    base=S+sum(S//p for p in pp)
    best=-S
    masks=[range(1<<j) for j in range(1,J+1)]
    for xs in product(*masks):
        if all(compat(a,b) for i,a in enumerate(xs) for b in xs[:i+1]):
            best=max(best,sum(w*x.bit_count() for w,x in zip(weights,xs))-base)
    return Fraction(best,S)

def clique(J, strip=True):
    compat.cache_clear()
    S=lcm(*range(1,J+2)); pp=primes(J)
    removed={p for p in pp if 2*p>J} if strip else set()
    values=[x for x in range(1,J+1) if x not in removed]
    base=S+sum(S//p for p in pp if p not in removed)
    vertices=[]
    for i in range(1,1<<len(values)):
        xs=[x for k,x in enumerate(values) if i>>k&1]
        mask=sum(1<<(x-1) for x in xs)
        if compat(mask,mask):
            v=tuple(S//x for x in xs)+(0,)*(J-len(xs))
            vertices.append((mask,v))
    vertices.sort(key=lambda x:(sum(x[1]),x[1]),reverse=True)
    best=0; nodes=0
    def search(v,rem):
        nonlocal best,nodes
        nodes+=1
        best=max(best,sum(v))
        rem=[(a,w) for a,w in rem if any(x>y for x,y in zip(w,v))]
        if not rem:return
        scores=[0]*J; suffix=[]
        for a,w in reversed(rem):
            scores=[max(x,y) for x,y in zip(scores,w)];suffix.append(tuple(scores))
        for idx,(a,w) in enumerate(rem):
            bound=sum(max(x,y) for x,y in zip(v,suffix[len(rem)-idx-1]))
            if bound<=best:break
            nv=tuple(max(x,y) for x,y in zip(v,w))
            tail=[(b,z) for b,z in rem[idx+1:] if compat(a,b)]
            search(nv,tail)
    search((0,)*J,vertices)
    return Fraction(best-base,S),len(vertices),nodes

if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=int, nargs="+", default=[4,5])
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--skip-large", action="store_true")
    args=parser.parse_args()
    for j in args.compare:
        b=baseline(j); c=clique(j)
        assert b==c[0],(j,b,c)
        rows=[]
        for i in range(args.runs):
            d={}
            for name,f in ((("old",baseline),("new",lambda J:clique(J)[0])) if i%2==0 else (("new",lambda J:clique(J)[0]),("old",baseline))):
                t=perf_counter();cpu=process_time();x=f(j);d[name]={"wall":perf_counter()-t,"cpu":process_time()-cpu}
                assert x==b
            rows.append(d)
        print(json.dumps({"J":j,"value":str(b),"rows":rows,"median_wall":{n:median(x[n]["wall"] for x in rows) for n in ("old","new")}}),flush=True)
    for j in (() if args.skip_large else (6,8,9,10,12,14,16)):
        t=perf_counter();v=clique(j);print(j,v,perf_counter()-t,flush=True)
