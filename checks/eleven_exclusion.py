"""Eliminate eleven endpoint pairs over the algebraic closure of F3.

Usage: python -B checks/eleven_exclusion.py PATH_TO_INTERPOLATION_EXECUTABLE
The proof and compilation commands are in proofs/eleven-exclusion.md.
No saved search output is read.
"""
from pathlib import Path
import subprocess
import sys
from flint import nmod_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
if len(sys.argv)!=2 or not Path(sys.argv[1]).is_file():
    raise SystemExit("Supply the compiled eleven_interpolate executable as argument.")
exe=Path(sys.argv[1]).resolve()

from eleven_frobenius import rho, Z, trivs
import eleven_exceptional  # Runs the separate norm and exceptional-root tests.

order=59048
P=1+rho*Z
Q=Z*(rho*Z-1)-rho**2
H=Z**2+rho**2*Z-rho
factors=(rho, Z, rho-1, P, -Q, H, rho-Z-1)

def bivariate(a,b,powers,shape):
    """The two inputs are consecutive trivariates, in the order of the proof."""
    f=a.resultant(b,2)
    d=rho**0
    assert len(powers)==len(factors)
    for factor, power in zip(factors,powers):
        d*=factor**power
    out,rem=divmod(f,d)
    assert not rem and out.degrees()==(*shape,0)
    print("Bivariate degrees",shape,flush=True)
    return out

def interpolate(forms):
    """All output coefficient lists are in ascending order, with zeros padded."""
    data=[str(len(forms))]
    for f in forms:
        assert f.degrees()[2]==0 and f.degrees()[1]>0
        data.append(str(len(f)))
        data.extend(f"{i} {j} {int(c)}" for (i,j,k),c in f.to_dict().items())
    u,w,_=forms[0].degrees()
    bounds=[u*f.degrees()[1]+w*f.degrees()[0] for f in forms[1:]]
    assert max(bounds)<order
    raw=subprocess.check_output([str(exe)],input=("\n".join(data)+"\n").encode())
    lines=raw.decode("ascii").splitlines()
    assert len(lines)==len(bounds)
    result=[]
    for bound,line in zip(bounds,lines):
        assert len(line)==order and set(line)<=set("012")
        f=nmod_poly([int(c) for c in line],3)
        assert f.degree()<=bound
        result.append(f)
    return result

def regression():
    # Compare against direct Sylvester resultants. Leading terms may vanish
    # on either or both sides of a specialized pair.
    x,y=rho,Z
    a=(x+1)*y**5+(x**2+1)*y**3+x**2-1
    b=(x-1)*y**4+y**3+2*x**2*y+x
    c=(x+1)*y**6+x**7*y+1
    d=(x+1)*y**4+(x+1)*y**2
    for A0,B0,C0 in [(a,b,c),(b,a,d),(d,a,c)]:
        for f,z0 in zip([B0,C0],interpolate([A0,B0,C0])):
            assert A0.resultant(f,1)==sum((int(w)*x**j for j,w in enumerate(z0)),x*0)

def main():
    import eleven_differences_check
    eleven_differences_check.check()
    regression()
    a,b,c,d=trivs
    R12=bivariate(a,b,(54,9,54,102,67,54,0),(144,128))
    R23=bivariate(b,c,(43,4,33,59,44,36,0),(219,196))
    R34=bivariate(c,d,(43,11,30,39,38,29,2),(165,129))
    p,q=interpolate([R12,R34,R23])
    x=nmod_poly([0,1],3)
    assert (p.degree(),q.degree())==(35231,49004)
    common=x**5682*(x-1)**1347*(x+1)**9566*(x*x-x-1)*(x*x+x-1)**2
    assert common.degree()==16601 and p.gcd(q)==common
    print("Univariate resultants verified. Monic gcd degree",common.degree())
    finish(R12,R23,R34)

def finish(R12,R23,R34):
    fp = fmpz_mod_poly_ctx(3)
    F9 = fq_default_ctx(modulus=fp([2,1,1]), var="a")
    F27 = fq_default_ctx(modulus=fp([2,2,2,1]), var="b")
    R = fq_default_poly_ctx(F9)
    Z = R.gen()
    a,b = F9.gen(), F27.gen()
    assert a**2+a-1 == 0 and b**3-b**2-b-1 == 0

    def gcd_z(r):
        g = R.zero()
        for f in (R12,R23,R34):
            coeff = [F9(0) for _ in range(f.degrees()[1]+1)]
            for (i,j,k), c in f.to_dict().items():
                assert k == 0
                coeff[j] += int(c)*r**int(i)
            g = g.gcd(R(coeff))
        return g

    def check_v(field,r,z):
        ring = fq_default_poly_ctx(field)
        g = ring.zero()
        for f in trivs:
            coeff = [field(0) for _ in range(f.degrees()[2]+1)]
            for (i,j,k), c in f.to_dict().items():
                coeff[k] += int(c)*r**int(i)*z**int(j)
            g = g.gcd(ring(coeff))
        assert g == ring.one()

    assert gcd_z(F9(-1)) == Z*(Z-1)**83*(Z**2+Z-1)*(Z**3-Z**2-Z-1)
    # Here Z=0 and Z=1 are excluded by Z(1+rho Z) != 0.
    for h in (a,a**3):
        assert gcd_z(h) == R.one()
        assert gcd_z(-h) == Z-1
        check_v(F9,-h,F9(1))
        check_v(F9,F9(-1),h)
    for t in (b,b**3,b**9):
        check_v(F27,F27(-1),t)
    print("All five nontrivial rho values excluded.")

if __name__=="__main__":
    main()
