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


def check_compositions():
    # Compare pointwise composites with both branches of the code law.
    def code(a, q):
        k = winding(a, q)
        if abs(k) * q == len(a):
            return k, a[0]
        return k, None

    def verify(f, g, r, cf, cg):
        h = tuple(g[x] for x in f)
        k, a = cf
        l, b = cg
        seed = None
        if a is not None and b is not None:
            t = 1 if l > 0 else -1
            seed = (b + t*a) % r
        assert code(h, r) == (l*k, seed), (f, g, h)

    sizes = (4, 6)
    data = {(p, q): [(a, code(a, q)) for a in all_maps(p, q)]
            for p in sizes for q in sizes}
    pairs = 0
    for (p, q), src in data.items():
        for r in sizes:
            for f, cf in src:
                for g, cg in data[q, r]:
                    verify(f, g, r, cf, cg)
                    pairs += 1
    # Both slopes and all seeds for C_8 -> C_4 -> C_2, winding ±2 at each stage.
    def saturated(p, q):
        for s in (1, -1):
            for a in range(0, q, 2):
                yield tuple((a + s*i) % q for i in range(p))
    for f in saturated(16, 8):
        for g in saturated(8, 4):
            verify(f, g, 4, code(f, 8), code(g, 4))
            pairs += 1
    print(f"Composition regression: {pairs} map pairs.")


if __name__ == "__main__":
    check_compositions()
