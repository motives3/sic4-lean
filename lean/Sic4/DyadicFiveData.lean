import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.CharP.Two

/-! Local data of five vertices after eliminating a sixth one. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

/-- The internal matrix is twice G. Both rectangular contact arrays
reduce to multiples of the same binary column, with a nonzero pair
at one common index. The pole hypothesis is kept separate. -/
structure FiveData (φ : R →+* F) (f : R →+* K) where
  H : Matrix (Fin 16) (Fin 16) K
  rank : H.rank ≤ 3
  l : Fin 5 → Fin 16
  G : Fin 5 → Fin 5 → R
  blk : ∀ i j, H (l i) (l j) = f (2*G i j)
  diag : ∀ i, G i i = 2
  opp : ∀ i j, i ≠ j → G i j + G j i + 2*G i j*G j i = 2
  z : Fin 5 → F
  bin : ∀ i, z i ^ 2 = z i
  s : Fin 5
  zs : z s = 1
  col : Fin 16 → Fin 5 → R
  row : Fin 16 → Fin 5 → R
  fc : ∀ x i, H (l i) x = f (col x i)
  fr : ∀ x i, H x (l i) = f (row x i)
  α : Fin 16 → F
  β : Fin 16 → F
  rc : ∀ x i, φ (col x i) = α x * z i
  rr : ∀ x i, φ (row x i) = β x * z i
  x : Fin 16
  ax : α x ≠ 0
  bx : β x ≠ 0
  xx : H x x = 4

/-- The order-two pivot on r,s with one extra row and column. -/
def minor₃ {ι L : Type} [CommRing L] (G : ι → ι → L) (r s i j : ι) : L :=
  (!![G r r, G r s, G r j; G s r, G s s, G s j; G i r, G i s, G i j]).det

end Sic4.Dyadic
