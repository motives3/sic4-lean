import Sic4.MarkDegree

/-! The field of squared cyclic Gram products is independent of the mark.
Using repeated-index triples as denominators includes all coincidences
among the four labels. -/

namespace Sic4.SIC

variable (S : SIC)

/-- Multiply three triangles through the mark. The extra opposite pairs
are the nonzero rational factors given by the repeated-index triangles. -/
theorem triple_square_mem (a i j k : Label) : S.triple i j k ^ 2 ∈ S.squaredMark a := by
  have factor : S.triple i j k =
      (S.triple a i j * S.triple a j k * S.triple a k i) /
      (S.triple a i i * S.triple a j j * S.triple a k k) := by
    apply (eq_div_iff (mul_ne_zero
      (mul_ne_zero (S.triple_nz a i i) (S.triple_nz a j j)) (S.triple_nz a k k))).mpr
    simp only [triple, S.unit]
    ring
  rw [factor, div_pow]
  simp only [mul_pow]
  have m := S.mem_squaredMark a
  exact div_mem (mul_mem (mul_mem (m _ _) (m _ _)) (m _ _))
    (mul_mem (mul_mem (m _ _) (m _ _)) (m _ _))

/-- Changing the mark leaves the square field unchanged. -/
theorem squaredMark_independent (a b : Label) : S.squaredMark a = S.squaredMark b := by
  have incl (u v : Label) : S.squaredMark u ≤ S.squaredMark v := by
    apply Subfield.closure_le.mpr
    rintro z ⟨i, j, rfl⟩
    exact S.triple_square_mem v u i j
  exact le_antisymm (incl a b) (incl b a)

end Sic4.SIC
