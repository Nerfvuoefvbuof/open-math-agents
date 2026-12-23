"""All finite count comparisons in Concentration.md. Python 3.9+.

Only integer arithmetic. The bounds T[7] and T[10] are proved in the note.
Run without -O so that assertions are enabled.
"""
from itertools import combinations, combinations_with_replacement
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run without -O")

def c2(x):
    return comb(x, 2)

def c3(x):
    return comb(x, 3)

T = [0,0,0,0,1]
for r in range(5,24):
    val = (r*T[-1] + r-4)//(r-3)
    T.append({7:12, 10:44}.get(r,val))
assert T == [0,0,0,0,1,3,6,12,20,30,44,61,82,107,137,172,212,258,310,369,435,508,589,678]

def maximum_blue(r):
    """Cap[d] is the largest qualifying blue count with d missed pairs.
    At r=22,23 use just the original cutoff, with no receiver."""
    if r >= 22:
        return [439 if r==22 else 511]
    caps = [-1]*(1+c2(r))
    for v,limit in ((22,440),(23,512)):
        for u in range(2,6):
            z = v-u
            if not r <= z <= 3*r:
                continue
            w = [(z+i)//r for i in range(r)]
            fixed = sum((v-a)*c2(a) for a in w)+c3(u)+(z-max(w))*c2(u)
            wt3 = sum(prod(g) for g in combinations(w,3))
            wt2 = sum(prod(g) for g in combinations(w,2))
            for d in range(len(caps)):
                # fixed + wt3*b/C(r,3) + u*wt2*d/C(r,2) < limit
                num = ((limit-fixed)*c2(r) - u*wt2*d)*c3(r)
                caps[d] = max(caps[d], (num-1)//(wt3*c2(r)))
    if r==7:
        # Include even the extra exact-receiver restriction in Extensions §4.
        caps[0] = max(4,caps[0])
    assert all(a>=b for a,b in zip(caps,caps[1:]))
    return caps

def base(k,d):
    return max(T[k], T[k+1]-d, c3(k)-max(k-2,0)*d)

def pure(r, caps):
    worst = 10**6
    for d,b in enumerate(caps):
        if b<0:
            continue
        # For an external receiver d=C(r,2), base(k,d)=T[k] here.
        if r<22 and d==c2(r):
            assert all(base(k,d)==T[k] for k in (r,r-1))
        def bound(k):
            return T[k] if r>=22 else base(k,d)
        for j in range(r-1):
            rem = r-j
            loss = min(rem*(j+1)//2, c2(rem+1))
            lo = max(bound(r)-r*(j+1)//2, bound(r-1)-loss)
            assert lo>b,(r,d,j,b,lo)
            worst = min(worst,lo-b)
    return worst

def compositions(r):
    # Sort the roles separately in 123 and 456, including zero sizes.
    groups = [[] for _ in range(r+1)]
    for g in combinations_with_replacement(range(r+1),3):
        if sum(g)<=r:
            groups[sum(g)].append(g)
    for a in range(r+1):
        for b in range(r-a+1):
            for g in groups[a]:
                for f in groups[b]:
                    yield g+f+(r-a-b,)

def mixed(r, caps):
    worst = 10**6
    checks = 0
    for a in compositions(r):
        k = max(a)
        if k==r:
            continue
        R = sum(map(c2,a))
        loss = min(k*R, r*k//2)
        blue = sum(T[i]+(r-i)*c2(i) for i in a)+prod(a[:3])+prod(a[3:6])-loss
        if r>=22:
            assert blue>caps[0], (r,a,blue)
            worst = min(worst,blue-caps[0])
            checks += 1
            continue
        for j,i in enumerate(a):
            other = 0
            if j<6:
                group = range(0,3) if j<3 else range(3,6)
                other = prod(a[h] for h in group if h!=j)
            forced = i*(r-i) + R-c2(i) + other
            for e in range(c2(i)+1):
                b = caps[forced+e]
                if b<0:
                    break
                lo = blue + base(i,e)-T[i]
                assert lo>b,(r,a,j,e,forced,b,lo)
                worst = min(worst,lo-b)
                checks += 1
    assert checks and worst>0
    return worst,checks

if __name__ == "__main__":
    print(" r | one role | mixed | mixed comparisons")
    total = 0
    for r in range(6,24):
        caps = maximum_blue(r)
        single = pure(r,caps)
        many,checks = mixed(r,caps)
        total += checks
        print(f"{r:2} | {single:8} | {many:5} | {checks:8}")
    print("Mixed comparisons:",total)
