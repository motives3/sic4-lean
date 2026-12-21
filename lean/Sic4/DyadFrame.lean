import Sic4.PoleTriangleResidual
import Sic4.DyadAlternatives

/-! A rank-four matrix written relative to a directed triangle. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] {N : Matrix ι ι F}

structure Frame (N : Matrix ι ι F) where
  t : Fin 3 → ι
  A : ι → Fin 3 → F
  B : ι → Fin 3 → F
  l : ι → F
  r : ι → F
  arc : ∀ i, N (t i) (t (i+1)) ≠ 0
  a : ∀ x i, A x i = N x (t (i+1)) / N (t i) (t (i+1))
  b : ∀ x i, B x i = N (t i) x
  expansion : ∀ x y, N x y = (∑ i, A x i * B y i) + l x * r y
  oriented : ∀ ⦃x y⦄, N x y ≠ 0 → N y x = 0

namespace Frame
variable (f : Frame N)

def bypass (i : Fin 3) : Set ι := {x | f.A x i ≠ 0 ∧ f.B x i ≠ 0}

include f in
theorem diag (x : ι) : N x x = 0 := by
  by_contra hn
  exact hn (f.oriented hn)

theorem reverse (x : ι) (i : Fin 3) : f.A x i * f.B x (i+1) = 0 := by
  rw [f.a, f.b]
  by_cases e : N x (f.t (i+1)) = 0
  · rw [e,zero_div,zero_mul]
  rw [f.oriented e,mul_zero]

end Frame

end Sic4.DyadSplit
