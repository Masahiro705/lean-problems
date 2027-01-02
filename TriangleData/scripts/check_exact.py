"""Independent Fraction and integer checks of exact inputs and coordinates.

The Lean theorems, not this regression, prove the general equivalences.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random


def U(a,b,c):
    return b*b+c*c-a*a


def H(a,b,c):
    return (2*b*c)**2-U(a,b,c)**2


def reference(a,b,c,p,q,r):
    return (a>0 and b>0 and c>0 and a<b+c and b<c+a and c<a+b
            and p==U(a,b,c)/(2*b*c) and q==U(b,c,a)/(2*c*a)
            and r==U(c,a,b)/(2*a*b))


def integer_check(a,b,c,p,q,r):
    A=a.numerator*b.denominator*c.denominator
    B=b.numerator*c.denominator*a.denominator
    C=c.numerator*a.denominator*b.denominator
    return (A>0 and B>0 and C>0 and A<B+C and B<C+A and C<A+B
            and 2*B*C*p.numerator==(B*B+C*C-A*A)*p.denominator
            and 2*C*A*q.numerator==(C*C+A*A-B*B)*q.denominator
            and 2*A*B*r.numerator==(A*A+B*B-C*C)*r.denominator)


def check():
    count=valid=square=flat=accepted=0
    for i in range(36**3):
        a,b,c=F(i%36+1), F(i//36%36+1), F(i//1296+1)
        h=H(a,b,c)
        assert h==(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)
        assert (h>0)==(a<b+c and b<c+a and c<a+b)
        count+=1
        valid+=h>0
        flat+=h==0
        scale=F(i%31+1,i%29+1)
        a,b,c=a*scale,b*scale,c*scale
        h=H(a,b,c)
        if h>0:
            root=F(isqrt(h.numerator),isqrt(h.denominator))
            if root*root==h:
                square+=1
                x,y=U(a,b,c)/(2*c),root/(2*c)
                assert x*x+y*y==b*b and (c-x)**2+y*y==a*a and y>0
                s,t=c/2,(b*b-c*x)/(2*y)
                R2=s*s+t*t
                assert R2==(s-c)**2+t*t==(s-x)**2+(t-y)**2
                assert R2*h==(a*b*c)**2
        p,q,r=U(a,b,c)/(2*b*c),U(b,c,a)/(2*c*a),U(c,a,b)/(2*a*b)
        if i%5==0:
            p+=F(1,101)
        ref=reference(a,b,c,p,q,r)
        assert ref==integer_check(a,b,c,p,q,r)
        accepted+=ref
    assert (count,valid,square,flat,accepted)==(46656,23346,249,1890,18655)
    rng=Random(20270102)
    for i in range(10000):
        a,b,c=(F(rng.randint(-20,30),rng.randint(1,13)) for _ in range(3))
        p,q,r=(F(rng.randint(-30,30),rng.randint(1,15)) for _ in range(3))
        if i%3==0 and a*b*c:
            p,q,r=U(a,b,c)/(2*b*c),U(b,c,a)/(2*c*a),U(c,a,b)/(2*a*b)
        assert reference(a,b,c,p,q,r)==integer_check(a,b,c,p,q,r)
    print(f"Exact controls: {count} ordered triples; {valid} strict, {square} square H, "
          f"{flat} flat; {accepted} accepted six-input records; 10000 varied records agree.")


if __name__=="__main__":
    check()
