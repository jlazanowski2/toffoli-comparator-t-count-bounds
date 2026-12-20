"""Exact checks for the proposed change of witness. Run with Python 3.11+.
A state is a list of Z[zeta_8] coordinates and a common factor 2^(-e/2).
No quantum library, numerical tolerances or external project code.
"""
from collections import Counter
from fractions import Fraction as Q
from random import Random

ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
def require(cond):
    if not cond:
        raise ArithmeticError("exact check failed")

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def phase(x,k):
    y = [0]*4
    for i,a in enumerate(x):
        y[(i+k)%4] += a if (i+k)%8 < 4 else -a
    return tuple(y)

def conj(x):
    return (x[0],-x[3],-x[2],-x[1])

def mul(x,y):
    z = [0]*4
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[(i+j)%4] += a*b if i+j<4 else -a*b
    return tuple(z)

def expval(state,a,b):
    v,e = state
    z = ZERO
    for j,amp in enumerate(v):
        z=add(z,phase(mul(conj(v[j^a]),amp),2*(a&b).bit_count()+4*(b&j).bit_count()))
    require(z[2]==0 and z[1]==-z[3])
    return Q(z[0],2**e), Q(z[1],2**e)

def h(state,i):
    v,e=state
    bit=1<<i
    return [add(v[j&~bit],phase(v[j|bit],4*bool(j&bit))) for j in range(len(v))],e+1

def t(state,i,sign=1):
    v,e=state
    return [phase(a,sign*((j>>i)&1)) for j,a in enumerate(v)],e

def cx(state,i,k):
    v,e=state
    return [v[j^(((j>>i)&1)<<k)] for j in range(len(v))],e

def fair_z(state,i,b):
    require(expval(state,0,1<<i)==(0,0))
    v,e=state
    return [a if (j>>i)&1==b else ZERO for j,a in enumerate(v)],e-1

def check(state):
    v,e=state
    require(e>=0 and expval(state,0,0)==(1,0))
    # The other embedding sends zeta to -zeta and fixes i.
    alt=[(a,-b,c,-d) for a,b,c,d in v],e
    require(expval(alt,0,0)==(1,0))
    norm=(Q(0),Q(0))
    spectra=Counter()
    for a in range(len(v)):
        for b in range(len(v)):
            r,u=expval(state,a,b)
            require(expval(alt,a,b)==(r,-u))
            norm=norm[0]+r*r+2*u*u, norm[1]+2*r*u
            require(abs(r)<=1 and 2*u*u<=1)
            if (r,u)==(0,0):
                continue
            for odd in (-9,-5,-3,-1,1,3,5,9):
                require((odd*r/2).denominator!=1 or (odd*u).denominator!=1)
            spectra['lifted']+=1
            spectra['rational']+=int((r/2).denominator!=1)
    require(norm==(len(v),0) and spectra['lifted']>=len(v))
    return spectra

def zero(w):
    return [ONE]+[ZERO]*((1<<w)-1),0

def main():
    rng=Random(20261219)
    for w in range(1,5):
        x=zero(w)
        for j in range(w):
            x=t(h(x,j),j)
        hist=check(x)
        require(hist['lifted']==3**w and hist['rational']==(3**w+(-1)**w)//2)
        print(f"T^{w}  required {2**w}, rational {hist['rational']}, generalized {hist['lifted']}")
    count=fair=total=0
    for w in range(1,5):
        for trial in range(16):
            x=zero(w)
            for _ in range(6*w):
                j=rng.randrange(w)
                op=rng.randrange(4)
                if op==0 and w>1:
                    x=cx(x,j,(j+1)%w)
                elif op in (1,2):
                    x=t(x,j,1 if op==1 else -1)
                else:
                    x=h(x,j)
            total+=check(x)['lifted']
            count+=1
            for i in range(w):
                if expval(x,0,1<<i)==(0,0):
                    for b in (0,1):
                        total+=check(fair_z(x,i,b))['lifted']
                        fair+=1
                    break
    print("PASS",count,"seeded circuit outputs,",fair,"fair projected outputs,",total,"nonzero Pauli coefficients tested across these outputs.")
    # Negative control. Bounding only one real embedding would accept this value.
    require(Q(1)**2 < 2 and 2 < Q(2)**2 and (Q(2)/2).denominator==Q(-1).denominator==1)
    print("Negative control: 2-sqrt(2) is short in the physical embedding but excluded by its conjugate.")
if __name__=='__main__':
    main()
