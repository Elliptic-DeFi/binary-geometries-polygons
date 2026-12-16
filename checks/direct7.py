"""Full seven-variable computation over QQ in the original coordinates.
Run with Python 3.13, SymPy 1.14. No parametrisation or saturation.
"""
from sympy import symbols,groebner,QQ
from itertools import combinations
if not __debug__: raise RuntimeError("assertions needed")
a,b,c,d,e,f,g=u=symbols("u0:7")
rows=[a+c*d*e*f-1,b+d*e*f*g-1,c+a*e*f**2*g**3-1,
      d+a*b*f*g**2-1,e+a*b*c*g-1,f+a*b*c**2*d-1,g+b*c**3*d**2*e-1]
def basis(polys): return groebner(polys,*u,domain=QQ,order='grevlex',method='buchberger')
G=basis(rows)
H=basis(rows[1:-1])
assert G.polys==H.polys
assert all(H.reduce(p)[1]==0 for p in rows)
support=[{i for i,v in enumerate(p.LM(order=G.order).exponents) if v} for p in G.polys]
dim=max(k for k in range(8) for v in combinations(range(7),k)
        if all(not t.issubset(v) for t in support))
assert dim==2
print('PASS both original and five middle equations have',len(G.polys),'identical reduced basis elements, quotient dimension',dim)
# The two damaged equations must fail exact normal-form tests.
assert G.reduce(rows[2]+a*e*f**2*g**3*(g-1))[1]!=0
assert G.reduce(rows[4]-1)[1]!=0
print('PASS 2 negative controls')
