"""Check the zero-level identities for j=1 over F3."""
import sympy as sp

a,w,L,T,D,p,q,o,n,t = sp.symbols("a w L T D p q o n t")
variables=(a,w,L,T,D,p,q,o,n,t)


def test(f):
    v=sp.Poly(sp.expand(f),*variables,modulus=3)
    assert v.is_zero,v

# On the triple, p=i, q=i^2, o=0, n=1.
ordinary=sp.zeros(6)
ordinary[1,2]=ordinary[2,1]=ordinary[1,5]=ordinary[5,1]=-1
ordinary[3,3]=-1
ordinary[4,4]=1
cubic=sp.zeros(6)
cubic[2,2]=cubic[5,5]=t
# Include first moments of S times p and q.
cubic[0,5]=cubic[5,0]=1
m=ordinary+cubic
for i in [-1,0,1]:
    V=sp.Matrix([1,i-1,i,0,1,i**2])
    m+=V*V.T
expected=sp.zeros(6)
expected[1,1]=expected[3,3]=-1
expected[2,2]=expected[5,5]=t-1
expected[1,2]=expected[2,1]=expected[4,4]=1
expected[4,5]=expected[5,4]=-1
for f in m-expected:
    test(f)

# The two entries at i=0,+1,-1.
translate={o:T-D,p:w+T-D,L:D-w,n:a-1-q}
for i in [-1,0,1]:
    g=-1+L*(i+i**2)-(n+o)+(p-q)*(1+i)
    h=-1+(-1+i)*(p+q)-(n-o)+(i-i**2)*L
    test((g-(-a+w+i*(T-q)+i**2*L)).subs(translate))
    test((h-(-a-w+i*(T+q)-i**2*L)).subs(translate))
    if i:
        test((g*h+1).subs(translate)-
             (1+a**2+T**2-D**2-q**2+i*(a*T-q*D)))
M=a*a+a+(a-1)*q
test((1-L*p-n**2+o**2).subs(translate) -
     (w*(T+D)-M+T**2-D**2-q**2+w**2))
test((q-a)*M**2-(q+a)*(1+a**2)*(q**2-1-a**2) -
     (a*q**3-(a**2+a)*q**2+(1-a**3-a**2)*q+a**4+a**3+a))
# The two labels with matching q and opposite w.
dec = sp.groebner([q**3-q+1,w**2+1],q,w,modulus=3)
def at_root(f):
    top,bottom = sp.together(f).as_numer_denom()
    assert dec.reduce(sp.expand(top))[1] == 0
    # Denominators in these expressions divide powers of (q-1)w.
    assert dec.reduce(sp.expand(bottom))[1] != 0

T0 = q*q/((q-1)*w)
D0 = -q/((q-1)*w)
L0 = D0-w
o0 = T0-D0
p0 = w+o0
n0 = 1-q
diff = n0*o0-L0*q
at_root(L0+1/((q-1)*w))
at_root(1-L0*p0-n0**2+o0**2)
at_root(diff-(q+1)/((q-1)*w))
for sign in (-1,1):
    g = -1+sign*L0*(-sign*p0+q)-(n0+sign*o0)**2-(sign*p0-q)*sign*L0
    at_root(g-n0**2-sign*diff)
at_root((n0**4-diff**2+1)*(q-1)**2+q)
test((q-1)**6+(q+1)**2+(q-1)**2+q-(q**3-q+1)*(q**3+q))
print("PASS conditional Gram, anchor equations, cubic and paired-product obstruction")
