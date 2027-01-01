"""Independent exact calculations with separate marginal distributions."""
from collections import Counter
A = (1,1,4,4,5,6)
B = (0,1,2,6,6,6)
d = Counter(b-a for a in A for b in B)
assert [d[i-6] for i in range(13)] == [1,2,4,3,2,2,5,5,6,0,0,6,0]
def convolve(xs, ys):
    out = Counter()
    for x, cx in xs.items():
        for y, cy in ys.items():
            out[x+y] += cx*cy
    return out
aa = bb = dd = Counter({0: 1})
for n in range(1, 129):
    aa, bb, dd = convolve(aa, Counter(A)), convolve(bb, Counter(B)), convolve(dd, d)
    less = 0
    wins_a = ties = 0
    for k in range(6*n+1):
        wins_a += aa[k]*less
        ties += aa[k]*bb[k]
        less += bb[k]
    wins_b = 36**n-wins_a-ties
    assert wins_a == sum(v for k,v in dd.items() if k<0)
    assert wins_b == sum(v for k,v in dd.items() if k>0)
    assert ties == dd[0]
    assert (wins_a>wins_b) == (n==4) and wins_a != wins_b
    if n==4:
        assert (wins_a,wins_b,ties)==(789540,789407,100669)
        print(f"n=4 exact A wins={wins_a}, B wins={wins_b}, ties={ties}")
print("Two independent exact convolution methods agree for all n=1..128.")
