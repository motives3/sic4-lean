import Sic4.ThirdQuartet
import Sic4.Triple

/-! Triangle signs of two labelled SICs. Dephasing at any vertex identifies
the edge signs with the link of that vertex in the two-graph. -/

noncomputable section
namespace Sic4.SIC

variable (S T : SIC)

/-- Ratio of the raw cyclic Gram products, with the second SIC in the numerator. -/
def triangleRatio (i j k : Label) : ℂ := T.triple i j k / S.triple i j k

/-- The sign hypothesis concerns only triangles with three distinct vertices. -/
def TriangleSigns : Prop :=
  ∀ i j k : Label, i ≠ j → j ≠ k → k ≠ i →
    S.triangleRatio T i j k = 1 ∨ S.triangleRatio T i j k = -1

private theorem cyclic_ne (i j k : Label) : S.triple i j k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (S.overlap_nonzero i j) (S.overlap_nonzero j k))
    (S.overlap_nonzero k i)

private theorem cyclic_dephase (a i j k : Label) :
    S.triple i j k = (S.dephaseAt a).triple i j k := by
  rw [triple_trace, triple_trace, dephase_projector, dephase_projector, dephase_projector]

private theorem row_eq (a i : Label) :
    overlap ((T.dephaseAt a).v a) ((T.dephaseAt a).v i) =
      overlap ((S.dephaseAt a).v a) ((S.dephaseAt a).v i) := by
  by_cases e : i = a
  · rw [e, (T.dephaseAt a).unit, (S.dephaseAt a).unit]
  rw [T.dephase_row a i e, S.dephase_row a i e]

private theorem adj (x y : Vec) : star (overlap x y) = overlap y x := by
  rw [overlap, overlap, ← Matrix.star_dotProduct]

private theorem col_eq (a j : Label) :
    overlap ((T.dephaseAt a).v j) ((T.dephaseAt a).v a) =
      overlap ((S.dephaseAt a).v j) ((S.dephaseAt a).v a) := by
  simpa only [adj] using congrArg star (row_eq S T a j)

/-- This identity holds for every pair of SICs, even for complex phase ratios. -/
theorem dephase_triangleRatio (a i j : Label) :
    overlap ((T.dephaseAt a).v i) ((T.dephaseAt a).v j) =
      S.triangleRatio T a i j * overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v j) := by
  have h : T.triple a i j = S.triangleRatio T a i j * S.triple a i j :=
    (div_mul_cancel₀ _ (cyclic_ne S a i j)).symm
  rw [cyclic_dephase T a, cyclic_dephase S a, triple, triple,
    row_eq S T, col_eq S T] at h
  apply mul_left_cancel₀ ((S.dephaseAt a).overlap_nonzero a i)
  apply mul_right_cancel₀ ((S.dephaseAt a).overlap_nonzero j a)
  rw [h]
  ring

/-- Identity on the four faces of a tetrahedron, before imposing any sign condition. -/
theorem triangleRatio_faces (a i j k : Label) :
    S.triangleRatio T i j k =
      S.triangleRatio T a i j * S.triangleRatio T a j k * S.triangleRatio T a k i := by
  apply (div_eq_iff (cyclic_ne S i j k)).mpr
  rw [cyclic_dephase T a, cyclic_dephase S a, triple, triple]
  rw [dephase_triangleRatio S T a i j, dephase_triangleRatio S T a j k,
    dephase_triangleRatio S T a k i]
  ring

variable {S T}

theorem TriangleSigns.all (h : S.TriangleSigns T) (a i j : Label) :
    S.triangleRatio T a i j = 1 ∨ S.triangleRatio T a i j = -1 := by
  have eq (e : overlap ((T.dephaseAt a).v i) ((T.dephaseAt a).v j) =
      overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v j)) :
      S.triangleRatio T a i j = 1 := by
    apply mul_right_cancel₀ ((S.dephaseAt a).overlap_nonzero i j)
    rw [← dephase_triangleRatio, one_mul, e]
  by_cases ai : a = i
  · exact Or.inl (eq (by rw [← ai, row_eq S T]))
  by_cases ij : i = j
  · exact Or.inl (eq (by rw [ij, (T.dephaseAt a).unit, (S.dephaseAt a).unit]))
  by_cases ja : j = a
  · exact Or.inl (eq (by rw [ja, col_eq S T]))
  exact h a i j ai ij ja

/-- The two positively dephased Gram matrices differ entrywise by signs. -/
theorem TriangleSigns.dephased (h : S.TriangleSigns T) (a i j : Label) :
    let x := overlap ((T.dephaseAt a).v i) ((T.dephaseAt a).v j)
    let y := overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v j)
    x = y ∨ x = -y := by
  dsimp only
  rw [dephase_triangleRatio S T]
  rcases h.all a i j with e | e
  · exact Or.inl (by rw [e, one_mul])
  · exact Or.inr (by rw [e, neg_one_mul])

theorem triangleRatio_rotate (S T : SIC) (a i j : Label) :
    S.triangleRatio T a i j = S.triangleRatio T i j a := by
  unfold triangleRatio triple
  congr 1 <;> ring

theorem TriangleSigns.reverse (h : S.TriangleSigns T) (a i j : Label) :
    S.triangleRatio T a j i = S.triangleRatio T a i j := by
  have e := congrArg star (dephase_triangleRatio S T a i j)
  rw [StarMul.star_mul, mul_comm, show star (S.triangleRatio T a i j) =
    S.triangleRatio T a i j by rcases h.all a i j with z | z <;> simp [z]] at e
  apply mul_right_cancel₀ ((S.dephaseAt a).overlap_nonzero j i)
  rw [← dephase_triangleRatio]
  simpa only [adj] using e

/-- Indicator of a negative face. Rotation and reversal preserve its value. -/
def negativeFace (S T : SIC) (a i j : Label) : ℕ := by
  classical
  exact if S.triangleRatio T a i j = -1 then 1 else 0

private theorem face_pow (h : S.TriangleSigns T) (a i j : Label) :
    (-1 : ℂ) ^ S.negativeFace T a i j = S.triangleRatio T a i j := by
  rcases h.all a i j with e | e <;> norm_num [negativeFace, e]

/-- Every four-set contains evenly many negative triangles. -/
theorem TriangleSigns.twoGraph (h : S.TriangleSigns T) (a i j k : Label) :
    Even (S.negativeFace T a i j + S.negativeFace T a i k +
      S.negativeFace T a j k + S.negativeFace T i j k) := by
  apply (neg_one_pow_eq_one_iff_even (show (-1 : ℂ) ≠ 1 by norm_num)).mp
  simp only [pow_add, face_pow h]
  rw [triangleRatio_faces S T a i j k, h.reverse a i k]
  have sq (x y : Label) : S.triangleRatio T a x y ^ 2 = 1 := by
    rcases h.all a x y with e | e <;> norm_num [e]
  calc
    _ = S.triangleRatio T a i j ^ 2 * S.triangleRatio T a i k ^ 2 *
        S.triangleRatio T a j k ^ 2 := by ring
    _ = _ := by rw [sq, sq, sq, one_mul, one_mul]

end Sic4.SIC
