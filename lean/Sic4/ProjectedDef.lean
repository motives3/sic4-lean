import Sic4.ThirdQuartet
import Sic4.QuartetSaturation
import Sic4.Marked

/-! Project away from the marked vector after dephasing at that label.
The zero row and column retain the original set of sixteen indices. -/

noncomputable section
namespace Sic4.SIC

def y (S : SIC) (a i : Label) : Vec :=
  if i = a then 0 else
    (1/2:ℂ) • ((Real.sqrt 5 : ℂ) • (S.dephaseAt a).v i - (S.dephaseAt a).v a)

def Z (S : SIC) (a : Label) : Matrix Label Label ℂ :=
  Matrix.of fun i j => overlap (S.y a i) (S.y a j)

end Sic4.SIC
