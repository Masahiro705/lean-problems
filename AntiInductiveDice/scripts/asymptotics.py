"""Independent integer check of the two-term expansion. Python standard library only."""
from collections import Counter, deque
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q

getcontext().prec = 45
pi = D("3.1415926535897932384626433832795028841971693993751")
counts = Counter(b-a for a in (1,1,4,4,5,6) for b in (0,1,2,6,6,6))
mom = [Q(sum(w*k**j for k,w in counts.items()),36) for j in range(6)]
assert mom == [1, 0, Q(61,6), -Q(1,2), Q(1283,6), Q(5,6)]
v,m3,m4,m5 = mom[2:]
a,b,d = -m3/6, (m5-10*m3*v)/120, (m4-3*v*v)/24
r = 3/v*(b/a-Q(1,12))+15*d/v**2-105*a*a/(6*v**3)
assert r == Q(1666737,1815848)
def dec(q):
    return D(q.numerator)/q.denominator
c0 = dec(2*a)/((2*pi).sqrt()*dec(v)*dec(v).sqrt())
c1 = c0*dec(r)

def gap(n):
    # P Q' = n P' Q, Q=P^n, P(0)=1. Only the preceding 11 terms are needed.
    terms = [(k+6,w) for k,w in counts.items() if k != -6]
    assert counts[-6] == 1 and n > 0
    prev = deque([1], maxlen=11)
    total, diff = 1,-1
    for k in range(1,11*n+1):
        z = sum(((n+1)*j-k)*w*prev[-j] for j,w in terms if j<=k)
        q,rem = divmod(z,k)
        assert rem == 0 and q>=0
        prev.append(q)
        total += q
        diff += q*((k>6*n)-(k<6*n))
    assert total == 36**n
    return Q(diff,total)

if __name__ == "__main__":
    assert gap(4)==Q(-133,36**4)
    print("moments", *mom)
    print("a, b, d, ratio", a,b,d,r)
    print("C0",c0)
    print("C1",c1)
    print("n   sqrt(n)*gap     n*(sqrt(n)*gap-C0)    n^2*(sqrt(n)*gap-C0-C1/n)")
    for n in (4,8,16,32,100,300,1000,3000,10000):
        y = D(n).sqrt()*dec(gap(n))
        print(f"{n:5} {y:.14f}   {n*(y-c0):.14f}    {n*(n*(y-c0)-c1):.14f}",flush=True)
    # Independent cross-check against direct convolution in the original variable.
    dist = Counter({0:1})
    for n in range(1,129):
        nxt = Counter()
        for j,w in counts.items():
            for k,freq in dist.items():
                nxt[j+k] += w*freq
        dist = nxt
        delta = sum(((k>0)-(k<0))*freq for k,freq in dist.items())
        assert gap(n) == Q(delta,36**n)
    print("Derivative recurrence agrees with direct convolution for n=1..128.")
