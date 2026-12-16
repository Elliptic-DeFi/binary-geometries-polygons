"""Exact bidirectional ideal check. Python 3.13, SymPy 1.14.
No random evaluation. See Sections 2 to 4 of the manuscript for the general proof."""
from sympy import symbols, groebner, QQ, prod, expand, Poly
from itertools import combinations
if not __debug__: raise RuntimeError("enable Python assertions")

def check(n,damage=''):
    N=n-3
    u=symbols("u:"+str(n))
    # Construct directly from polygon incidence.
    M=[1]*n
    for i,j in combinations(range(n),2):
        if (j-i)%n in (1,n-1): continue
        d=1 if i in (0,1) else j-i-1
        M[i]*=u[j]**d
        M[j]*=u[i]**d
    if damage=='power': M[2]*=u[-1]
    f=[u[j]+M[j]-1 for j in range(n)]
    I=range(1,N+1)
    a={i:prod(u[2:i+2]) for i in I}
    b={i:prod(u[i+2:]) for i in I}
    l=prod(u[2:])
    x={i:1-b[i] for i in I}
    x[N+1]=a[N]-l
    if damage=='last': x[N+1]+=1
    q={i:u[0]*prod(b[k] for k in I if k>i) for i in I}
    def eq(v,w):
        assert expand(v-w)==0
    # Explicit combinations of the n-2 middle rows in the ORIGINAL ring.
    A={1:-f[2]};B={1:-f[1]}
    for i in range(1,N):
        B[i+1]=B[i]+u[1]*prod(a[k] for k in I if k<i)*A[i]+b[i+1]*f[i+2]
        A[i+1]=A[i]-q[i+1]*B[i+1]-a[i]*f[i+2]
    eq(A[N],-f[0]);eq(B[N],-f[-1])
    e={i:B[i+1]-a[i]*B[i] if i<N else 0 for i in I}
    for i in I:
        eq((1-x[i])*x[i+1]-l*x[i],b[i]*e[i])
    def inverse(L,X):
        z=[1-L-X[N+1],X[1],L+X[2]]
        z.extend(1-X[i]*(1-L-X[i+2]) for i in range(1,N))
        z.append(1-X[N])
        if damage=='inverse': z[3]+=1
        return z
    comb=[-A[N],-B[1],-e[1]]
    comb.extend(f[i+2]+B[i]*q[i+1]+x[i]*(A[i+1]-e[i+1]) for i in range(1,N))
    comb.append(0)
    for j,z in enumerate(inverse(l,x)): eq(u[j]-z,comb[j])
    # Reverse inclusion. Work directly modulo the chain Groebner basis.
    L=symbols('L')
    X=(None,)+symbols('x1:'+str(N+2))
    C=[(1-X[i])*X[i+1]-L*X[i] for i in I]
    if damage=='relation': C[-1]+=1
    G=groebner(C,*X[1:],L,order="lex",domain=QQ)
    def red(v): return G.reduce(v)[1]
    Z=inverse(L,X)
    # Modular multiplication keeps total degrees small. The factors used
    # are obtained from the original u-polynomials, including all powers.
    def ev(v):
        ans=0
        for mon,c in Poly(v,*u,domain=QQ).terms():
            term=c
            for j,d in enumerate(mon):
                for _ in range(d): term=red(term*Z[j])
            ans+=term
        return red(ans)
    for v in f: assert ev(v)==0
    assert red(ev(l)-L)==0
    for i in range(1,N+2): assert red(ev(x[i])-X[i])==0
    # Krull dimension = largest coordinate support avoiding all initial monomials.
    supp=[{k for k,d in enumerate(p.LM(order=G.order).exponents) if d} for p in G.polys]
    dim=max(len(s) for k in range(N+3) for s in combinations(range(N+2),k)
            if not any(t.issubset(s) for t in supp))
    assert dim==2
    print(f"PASS n={n}  middle rows={n-2}  chain basis={len(G.polys)}  dim={dim}  two inverse maps",flush=True)
for n in (4,5,6,7,8,9):check(n)
for err in ('power','last','inverse','relation'):
    try:check(7,err)
    except AssertionError:continue
    raise RuntimeError('corruption accepted: '+err)
print('PASS 4 negative controls')
