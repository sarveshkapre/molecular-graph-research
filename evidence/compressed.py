"""Certify the mixed-step cancellation used to absorb large Bezout coefficients.
All differences computed in Z[T]. Orders 1..256 use the actual determinant choices.
For small k additionally multiply out the complete signed histogram.
"""
from determinant import test,bezout,val,W,check_elim,prod,combine,weight,Counter,factorial,root,json
from math import prod as multiply


def steps(k,j):
    t=min(j,k//4)
    a,b=divmod(j-t,k)
    u=k-3*t
    q,r=divmod(b,u)
    S=[1,1,2]*t+[2**q]*(u-r)+[2**(q+1)]*r
    assert len(S)==k and max(S)<=16 and sum(S)<=16*k
    assert multiply(S)*(1<<a)**k==1<<j
    return t,a,S


def scaled(nums,k):
    f=1<<(k//4)
    c=bezout([nums[0]]+[v*f for v in nums[1:]])
    c=c[:1]+[f*v for v in c[1:]]
    assert all(v%f==0 for v in c[1:]) and sum(x*y for x,y in zip(c,nums))==1
    return c


def run(maxk=256):
    R=json.loads((root/'det-check.json').read_text())
    results=[]
    for k in range(1,maxk+1):
        from determinant import candidates
        from math import gcd
        from itertools import product
        m=val(W(),k);z=m;Q=[W()]
        if z!=1:
            for b,c in product(candidates(k,True,m),candidates(k,False,m)):
                H=prod(check_elim(b),check_elim(c))
                v=gcd(z,val(H,k))
                if v!=z:z=v;Q.append(H)
                if z==1:break
        assert len(Q)-1==R[k-1]['extra'] and z==1
        F=Counter(); cs=scaled([val(v,k) for v in Q],k)
        bits=0;upper=0;actual=0;hi=0;cache={}
        for i,(U,v) in enumerate(zip(Q,cs)):
            for j in range(abs(v).bit_length()):
                if not (abs(v)>>j)&1:continue
                t,a,S=steps(k,j);sg=1 if v>0 else -1
                bits+=1
                assert not i or t==k//4
                upper+=(6**t)*(2**(k-3*t))
                hi=max(hi,a)
                if k<=20:
                    H=weight(S);L=sum(map(abs,H.values()))
                    assert L<=6**t*2**(k-3*t)
                    actual+=L
                    F=combine((1,F),(sg,prod(U,Counter({2**a:1}),H)))
        h=k//4
        assert upper<=4*2**k+bits*6**h*2**(k-3*h)
        if k<=20:
            assert all(val(F,e)==(0 if e<k else factorial(k)) for e in range(k+1))
        results.append(dict(order=k,bits=bits,largest_scale_exponent=hi,relative_mass_bound=upper/2**k,
             relative_mass=actual/2**k if actual else None,changed_bins=len(F) if F else None))
        if k<=6 or not k%32:print(results[-1],flush=True)
    (root/'compressed-check.json').write_text(json.dumps(results,indent=1)+'\n')
    print('largest observed relative upper bound',max(r['relative_mass_bound'] for r in results))
    for k in range(1,41):
        for j in range(3*k+1):
            t,a,S=steps(k,j)
            h=weight(S)
            assert sum(map(abs,h.values()))<=6**t*2**(k-3*t)
            assert val(h,k)*(2**a)**k==2**j*factorial(k)
    print('All 2500 individual digit checks passed.')

if not __debug__:
    raise RuntimeError("Run without Python optimization so all checks execute")

if __name__=='__main__':run()
