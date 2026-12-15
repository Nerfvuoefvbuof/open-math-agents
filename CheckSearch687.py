from itertools import combinations,product
import math
from Compute687 import cover,solve,primes_through

def brute(n, primes):
    return any(all(any(j % p == r for p, r in zip(primes, c)) for j in range(n))
               for c in product(*map(range,primes)))

num=0
for k in range(5):
    for primes in combinations((2,3,5,7,11),k):
        for n in range(16):
            w,c=cover(n, primes)
            assert (w is not None)==brute(n, primes),(n,primes)
            if w is not None:
                assert all(any(j%p == r for p,r in w) for j in range(n))
            num+=1
print(f'{num} small covers independently checked against all residue assignments.')
for x in (0,1,2,3,4,5,6,7,9,10,11,13,17,18,19):
    primeprod=math.prod(primes_through(x))
    last=1
    y=0
    for i in range(2, primeprod+2):
        if math.gcd(i,primeprod)==1:
            y=max(y,i-last-1)
            last=i
    assert solve(x)[0]==y,(x,solve(x)[0],y)
    print(x,y)
