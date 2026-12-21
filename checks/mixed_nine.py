"""Exact checks for the six-doubleton obstruction and the remaining Jacobian."""
from itertools import product
from sympy import Poly, diff, expand, symbols

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def scalar_zero(expr):
    expr = expand(expr)
    assert not expr or Poly(expr, *sorted(expr.free_symbols, key=str), modulus=3).is_zero


def check_frame():
    # Coordinates are already sheared. Only universal moment identities are used.
    u,x,c,h,y,v = symbols('u x c h y v')
    letters=(u,x,c,h,y,v)

    def m(value):
        out=0
        for powers,w in Poly(value,*letters).terms():
            A,B=([j for j in range(3) for _ in range(powers[j+k])] for k in (0,3))
            if len(A)+len(B)<=1: scalar=0
            elif len(A)+len(B)==2: scalar=int(len(A)==len(B) and A==B)
            elif len(A)+len(B)==3:
                assert A and B
                scalar=0
            else:
                assert len(A)==len(B)==2
                scalar=-(int(A==B) + int(A==B[::-1]))
            out+=w*scalar
        return out

    B,D,x0,y0=symbols('B D x0 y0')
    scalar_zero(u*(h+B*(y-D*v))+(x-B*u)*(y-D*v)+(c+D*x)*v-u*h-x*y-c*v)
    scalar_zero(m((x-x0)**2*(y-y0))+2*x0)
    scalar_zero(m((y-y0)**2*(x-x0))+2*y0)
    first=(x,y,x*v,y*u)
    for i,j in product(range(4),repeat=2):
        scalar_zero(m(first[i]*first[j])-int(i+j==1))
    for f,g in product(first,(h,c,u*h,v*c)):
        scalar_zero(m(f*g))

    e,f,H,C=symbols("e f H C")
    D0=u*v+f*u-e*v
    R1=(u-e)*H-f*C
    R2=e*H+(v+f)*C
    scalar_zero((v+f)*R1+f*R2-D0*H)
    scalar_zero((u-e)*R2-e*R1-D0*C)
    scalar_zero(f*u-(e-u)*v-D0)
    scalar_zero(e*v-(v+f)*u+D0)
    scalar_zero((1-x*y)-(1+2*x*y))


def check_cubics():
    u,v,a,be,de,t,E,F0,G,b=symbols('u v a be de t E F0 G b')
    # t=lambda. Products are multiplied by t to avoid quotient arithmetic.
    F=u**3+t*v**3-a-be*u-de*u*v
    Q=t*u*v**2-u**2+t*(E*u+F0*v+G)
    J=diff(F,u)*diff(Q,v)-diff(F,v)*diff(Q,u)
    J0=be*u*v-be*F0+de*(G-E*u)
    scalar_zero(J-t*J0+de*Q)
    # m(u^4)=m(uv^3)=0, m(u^3v)=b, m(v^4)=-b/t.
    # Known moments needed in t*m(q*Q) for q of degree two.
    M={(3,1):t*b,(0,4):-b,(2,3):b}
    for R in [u*u,u*v,v*v]:
        w=Poly(Q*R,u,v)
        scalar_zero(sum(M.get(pair,0)*val for pair,val in w.terms()))


def check_profiles():
    profiles={(a,b,c) for a,b,c in product(range(10),repeat=3)
              if a+b+c==9 and a+2*b+4*c==15}
    assert profiles=={(3,6,0),(5,3,1),(7,0,2)}
    for _,n,_ in profiles:
        assert max(9-n,n)>=6 and n!=9
    # In F_9 with i^2=-1, a sum of six terms (-1 +/- i)
    # counted twice cannot have real part 1.
    for signs in product((-1,1),repeat=6):
        assert ((-12)%3,(2*sum(signs))%3)!=(1,0)


if __name__=="__main__":
    check_frame()
    check_cubics()
    check_profiles()
    print("Odd parts, mixed Jacobian, coefficient signs and multiplicity profiles passed.")
