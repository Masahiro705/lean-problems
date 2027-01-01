"""Independent exhaustive regression, not used in Lean's theorem proofs."""
from collections import Counter, deque

def edge(i, a, b, q):
    return a == b or ((b-a) % q in (1, q-1) and a%2 == i%2 and b%2 == (i+1)%2)

def all_maps(p, q):
    def extend(seq):
        if len(seq) == p:
            if edge(p-1, seq[-1], seq[0], q):
                yield tuple(seq)
        else:
            for b in range(q):
                if edge(len(seq)-1, seq[-1], b, q):
                    yield from extend(seq+[b])
    for a in range(q):
        yield from extend([a])

def winding(a, q):
    return sum(0 if x == y else 1 if (y-x)%q == 1 else -1
               for x, y in zip(a, a[1:]+a[:1]))//q

def check(m,n):
    p,q=2*m,2*n
    maps=set(all_maps(p,q))
    unvisited=maps.copy()
    signatures=Counter()
    while unvisited:
        a=unvisited.pop()
        k=winding(a,q)
        queue=deque([a])
        size=0
        while queue:
            x=queue.popleft()
            assert winding(x,q)==k
            size+=1
            for i in range(p):
                for d in (-1,1):
                    y=x[:i]+((x[i]+d)%q,)+x[i+1:]
                    if y in unvisited:
                        unvisited.remove(y)
                        queue.append(y)
        signatures[k]+=1
        if abs(k)*n == m:
            assert size==1
    expected={k: n if abs(k)*n==m else 1 for k in range(-(m//n),m//n+1)}
    assert signatures==expected,(m,n,signatures,expected)
    return len(maps),sum(signatures.values())

if __name__ == "__main__":
    maps=classes=0
    for m in range(2,7):
        for n in range(2,5):
            a,b=check(m,n)
            maps+=a
            classes+=b
            print(f"C_{m} -> C_{n}: {a} maps, {b} classes")
    assert maps==150368
    print(f"Independent exhaustive regression: {maps} maps, {classes} classes.")
