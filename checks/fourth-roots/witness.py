"""Verify the explicit six-by-eight rectangle by Gaussian integer arithmetic."""
from collections import Counter
from itertools import combinations as choose, permutations

exponents = ("00000000", "21333202", "12130122", "00112233", "33322021", "02123323")
v = [(1,0),(0,1),(-1,0),(0,-1)]


def minors(d):
    perm = [(s,(-1)**sum(s[i]>s[j] for i,j in choose(range(d),2)))
            for s in permutations(range(d))]
    for rows in choose(range(6),d):
        for cols in choose(range(8),d):
            a = b = 0
            for s,sign in perm:
                x,y = v[sum(int(exponents[i][cols[k]]) for i,k in zip(rows,s)) % 4]
                a += sign*x
                b += sign*y
            yield cols,a,b


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    m4 = list(minors(4))
    hist = Counter(a*a+b*b for _,a,b in m4)
    print("Fourth-order squared norms:",sorted(hist.items()))
    assert sum(hist.values()) == 1050 and 0 not in hist
    m5 = list(minors(5))
    assert len(m5)==336 and all((a,b)==(0,0) for _,a,b in m5)
    print("Vanishing fifth-order minors:",len(m5))
    for p,r in [(3,None),(5,2),(5,3)]:
        def nz(a,b):
            return a%p or b%p if r is None else (a+r*b)%p
        z = sum(not nz(a,b) for _,a,b in m4)
        counts=[sum(1 for c,a,b in m4 if j not in c and nz(a,b)) for j in range(8)]
        print("Prime",p,"i maps to",r if r is not None else "a generator of mu4",
              "vanishing fourth-order minors:",z,"after deleting one column at least",min(counts),"nonzero")
        assert min(counts)>0
