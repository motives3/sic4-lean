import Sic4.TriangleSign
import Sic4.Marked
import Mathlib.Tactic.FieldSimp

/-! Products of the fourteen triangle phases on a directed edge recover
sixteenth powers of the triangle phases. The discrepancy between two
labelled SICs with the same products is a root-of-unity 2-cocycle. -/

noncomputable section
namespace Sic4.SIC
open Finset

variable (S T : SIC)

/-- Normalize the Gram entries to modulus one, keeping diagonal entries one. -/
def gramPhase (i j : Label) : ℂ :=
  (if i = j then 1 else (Real.sqrt 5 : ℂ)) * overlap (S.v i) (S.v j)

def trianglePhase (i j k : Label) : ℂ :=
  S.gramPhase i j * S.gramPhase j k * S.gramPhase k i

def rowPhaseProduct (i : Label) : ℂ := ∏ k, S.gramPhase i k

/-- For distinct endpoints this product has exactly fourteen factors. -/
def edgePhaseProduct (i j : Label) : ℂ :=
  ∏ k ∈ (univ.erase i).erase j, S.trianglePhase i j k

@[simp] theorem gramPhase_self (i : Label) : S.gramPhase i i = 1 := by
  simp [gramPhase, S.unit]

theorem gramPhase_unit (i j : Label) : Complex.normSq (S.gramPhase i j) = 1 := by
  by_cases e : i = j
  · simp [e]
  rw [gramPhase, if_neg e, map_mul, S.angle i j e, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

theorem gramPhase_cancel (i j : Label) : S.gramPhase i j * S.gramPhase j i = 1 := by
  have adj : star (overlap (S.v i) (S.v j)) = overlap (S.v j) (S.v i) := by
    rw [overlap, overlap, ← Matrix.star_dotProduct]
  have he : star (S.gramPhase i j) = S.gramPhase j i := by
    by_cases e : i = j
    · simp [e]
    rw [gramPhase, gramPhase, if_neg e, if_neg (Ne.symm e), StarMul.star_mul, adj,
      Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [← he, Complex.star_def, Complex.mul_conj, gramPhase_unit, Complex.ofReal_one]

theorem gramPhase_ne_zero (i j : Label) : S.gramPhase i j ≠ 0 :=
  left_ne_zero_of_mul_eq_one (S.gramPhase_cancel i j)

theorem trianglePhase_ne_zero (i j k : Label) : S.trianglePhase i j k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (S.gramPhase_ne_zero i j) (S.gramPhase_ne_zero j k))
    (S.gramPhase_ne_zero k i)

theorem rowPhaseProduct_ne_zero (i : Label) : S.rowPhaseProduct i ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => S.gramPhase_ne_zero i k

theorem trianglePhase_eq_markedPhase (i j k : Label) (ij : i ≠ j) (jk : j ≠ k)
    (ki : k ≠ i) : S.trianglePhase i j k = S.markedPhase i j k := by
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  simp only [trianglePhase, gramPhase, if_neg ij, if_neg jk, if_neg ki, markedPhase, triple]
  conv_rhs => lhs; lhs; rw [← hs]
  ring

@[simp] theorem trianglePhase_left (i j : Label) : S.trianglePhase i i j = 1 := by
  rw [trianglePhase, gramPhase_self, one_mul, gramPhase_cancel]

@[simp] theorem trianglePhase_middle (i j : Label) : S.trianglePhase i j j = 1 := by
  rw [trianglePhase, gramPhase_self, mul_one, gramPhase_cancel]

@[simp] theorem trianglePhase_right (i j : Label) : S.trianglePhase i j i = 1 := by
  rw [trianglePhase, gramPhase_self, mul_one, gramPhase_cancel]

theorem edgePhaseProduct_all (i j : Label) :
    S.edgePhaseProduct i j = ∏ k, S.trianglePhase i j k := by
  by_cases e : i = j
  · simp [e, edgePhaseProduct]
  rw [edgePhaseProduct, ← prod_erase_mul univ (S.trianglePhase i j) (mem_univ i),
    ← prod_erase_mul (univ.erase i) (S.trianglePhase i j) (by simp [Ne.symm e] : j ∈ univ.erase i),
    trianglePhase_middle, trianglePhase_right, mul_one, mul_one]

/-- The row factors account for the choice of phases of the sixteen vectors. -/
theorem edgePhaseProduct_eq (i j : Label) :
    S.edgePhaseProduct i j =
      S.gramPhase i j ^ 16 * S.rowPhaseProduct j / S.rowPhaseProduct i := by
  have h (k : Label) : S.gramPhase k i = (S.gramPhase i k)⁻¹ :=
    eq_inv_of_mul_eq_one_left (S.gramPhase_cancel k i)
  rw [edgePhaseProduct_all]
  simp only [trianglePhase, prod_mul_distrib, prod_const, card_univ, Label, Fintype.card_fin,
    h, prod_inv_distrib, rowPhaseProduct, div_eq_mul_inv]

/-- Taking the product around a triangle cancels all row factors. -/
theorem trianglePhase_pow_sixteen (i j k : Label) :
    S.trianglePhase i j k ^ 16 =
      S.edgePhaseProduct i j * S.edgePhaseProduct j k * S.edgePhaseProduct k i := by
  rw [trianglePhase, mul_pow, mul_pow, edgePhaseProduct_eq, edgePhaseProduct_eq,
    edgePhaseProduct_eq]
  field_simp [S.rowPhaseProduct_ne_zero]

/-- Normalization cancels in the ratio even when labels coincide. -/
theorem trianglePhase_ratio (i j k : Label) :
    T.trianglePhase i j k / S.trianglePhase i j k = S.triangleRatio T i j k := by
  unfold triangleRatio
  apply (div_eq_div_iff (S.trianglePhase_ne_zero i j k)
    (mul_ne_zero (mul_ne_zero (S.overlap_nonzero i j) (S.overlap_nonzero j k))
      (S.overlap_nonzero k i))).mpr
  unfold trianglePhase gramPhase triple
  ring

/-- The usual multiplicative 2-cocycle equation, valid without a sign assumption. -/
theorem triangleRatio_cocycle (a i j k : Label) :
    S.triangleRatio T i j k * S.triangleRatio T a i k =
      S.triangleRatio T a i j * S.triangleRatio T a j k := by
  have d (x y : Label) : S.triangleRatio T x y x = 1 := by
    rw [← trianglePhase_ratio, trianglePhase_right, trianglePhase_right, div_one]
  have rev := S.triangleRatio_faces T a k i k
  rw [d, ← trianglePhase_ratio S T a k k, trianglePhase_middle, trianglePhase_middle,
    div_one, mul_one] at rev
  rw [triangleRatio_faces S T a i j k, mul_assoc (_ * _), ← rev, mul_one]

/-- Equality is required only on directed edges with distinct endpoints. -/
theorem triangleRatio_pow_sixteen
    (h : ∀ i j, i ≠ j → S.edgePhaseProduct i j = T.edgePhaseProduct i j)
    (i j k : Label) : S.triangleRatio T i j k ^ 16 = 1 := by
  have he (a b : Label) : T.edgePhaseProduct a b = S.edgePhaseProduct a b := by
    by_cases e : a = b
    · simp [e, edgePhaseProduct]
    exact (h a b e).symm
  rw [← trianglePhase_ratio, div_pow, T.trianglePhase_pow_sixteen, he, he, he,
    ← S.trianglePhase_pow_sixteen, div_self (pow_ne_zero _ (S.trianglePhase_ne_zero i j k))]

/-- In the gauge fixed at any one label, all Gram entries have the same
sixteenth powers. This does not assert equality of the entries. -/
theorem dephase_overlap_pow_sixteen
    (h : ∀ i j, i ≠ j → S.edgePhaseProduct i j = T.edgePhaseProduct i j)
    (a i j : Label) :
    overlap ((T.dephaseAt a).v i) ((T.dephaseAt a).v j) ^ 16 =
      overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v j) ^ 16 := by
  rw [dephase_triangleRatio S T a i j, mul_pow, triangleRatio_pow_sixteen S T h, one_mul]

end Sic4.SIC
