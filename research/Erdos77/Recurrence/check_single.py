"""Scalar certificate for the joint ordinary and logarithmic density estimates.
All acceptance tests use rational arithmetic. Floats only suggest witnesses.
Run in this directory with all supplied Lean files and Python 3.10+.
"""
from fractions import Fraction as F
from math import log, exp, floor, ceil
from pathlib import Path
import re
assert __debug__
b,U=F('.34657359'),F('1.1336452002')
scale=10**14
def lo(x):return F(floor(x*scale),scale)
def hi(x):return F(ceil(x*scale),scale)
def small(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    y=z*z
    p=F(0)
    for k in range(18,-1,-1):p=p*y+F(2,2*k+1)
    return lo(z*p),hi(z*p+2*z**39/(39*(1-y)))
l2,h2=small(F(2))
assert l2>2*b
def logs(x):
    assert x>0
    t=0
    while x<1: x*=2;t-=1
    while x>2: x/=2;t+=1
    l,h=small(x)
    return l+min(t*l2,t*h2),h+max(t*l2,t*h2)
def expBounds(x):
    assert 0<x<3
    p=s=F(1)
    for i in range(1,33):p=p*x/i;s+=p
    return lo(s),hi(s+p*x/33/(1-x/34))

def read(m):return Path(__file__).with_name(m+'.lean').read_text('utf-8-sig')
def pairs(t):
    return [(F(int(a),10**11),F(int(c),10**11)) for a,c in re.findall(r'⟨(\d+),\s*(\d+)⟩',t)]
t=read('Improved')
raw=pairs(t[t.index('def lines0'):t.index('def candidates')])
print("Base lines",len(raw))
t=read('WeightedExtra')
raw+=pairs(t[t.index('def Y :'):].split(']')[0])
assert (F('0.133601'),F('1.72391604973')) in raw
for module,block in [('Refined','extraLines'), ('WeightedPlus','Yplus'),('Sharp','sharpAux'), ('Wide','stageLines'), ('Wide','wideAux'), ('Iterated','iterAux')]:
    t=read(module)
    raw+=pairs(t[t.index('def '+block+' :'):].split(']')[0])
raw=sorted(set(raw))
assert len(raw)==253
print('Total distinct supports',len(raw))
bounds=[]
for A,B in raw:
    l,h=expBounds(B)
    bounds.append((A,B,1-1/l,logs(h-1)[1]))
def suggest(s):
    a,c=0.0,.5
    def val(v):
        entropy=-v*log(v)-(1-v)*log(1-v)
        return min((ai+entropy+v*r,i) for i,(ai,bi,vmax,r) in enumerate(fast) if v<vmax)
    for _ in range(42):
        mid=(a+c)/2
        if val(mid)[0] < float(s):a=mid
        else:c=mid
    v=F(floor(a*10**7)-1,10**7)
    i=val(float(v))[1]
    A,B,vmax,r=bounds[i]
    assert 0<v<vmax and v<F(1,2)
    assert A-v*logs(v)[0]-(1-v)*logs(1-v)[0]+v*r<s
    return hi(-logs(v*(1-v))[0])
fast=[tuple(map(float,row)) for row in bounds]
N=2048
xs=[b+(U-b)*i/N for i in range(N+1)]
g=[(F(1),F(1))]
vs=[]
for x,y in zip(xs,xs[1:]):
    v=suggest(x)
    assert v>U and (not vs or v<=vs[-1])
    vs.append(v)
    l,h=g[-1]
    r=(v-y)/(v-x)
    g.append((lo(l*r),hi(h*r)))


pp=[(x,l,h) for x,(l,h) in zip(xs,g)]
lp=[(logs(p/b)[1],logs(h)[1]) for x,p,(_,h) in zip(xs,xs[1:],g)]
print('end g',float(g[-1][1]))
assert all(0<l<=h<=1 for l,h in g)

ordinary=list(map(F,['.09688','.27561','.37491','.43975','.45434']))
logarithmic=list(map(F,['.04479','.13919','.20018','.24517','.25614']))
for ix,alpha in enumerate([F(1,3),F('.4'),F('.45'),F('.49'),F(1,2)]):
    C=max(max(F(0),p-b/alpha)/(p-b*h) for p,l,h in pp if p>2*b)
    L1=logs(1/alpha)[0]
    H=max(max(p-L1,F(0))/(p-h) for p,h in lp)
    assert C<ordinary[ix] and H<logarithmic[ix]
    print('alpha',alpha,'ordinary <',ordinary[ix],'logarithmic <',logarithmic[ix])
def interpolate(p,k):
    for i,(x,y) in enumerate(zip(xs,xs[1:])):
        if x<=p<=y:return ((p-x)*g[i+1][k]+(y-p)*g[i][k])/(y-x)
    raise ValueError
assert U/(2*b)<F('1.636')
assert 2*interpolate(U/2,0)/interpolate(2*b,1)>F('2.1518')
assert U/(4*b)<1-F('.18224')
assert U/(4*b)<(1-F('.0957'))**2
assert U*F('0.3057161')<b
print('Excluded ratios [1.636,2.1518], exponents 0.18224 and 0.0957 checked.')
print('All comparisons passed.')
