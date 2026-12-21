import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local equations in a comparison of two rank-four projections. -/

namespace Sic4.Defect

variable {K : Type*} [Field K]

/-- Distinct projective classes are orthogonal for the alternating
pairing. No division by a projective coordinate is needed. -/
theorem class_pairing {t t' s s' a b : K}
    (h : t' * s * a + t * s' * b = t * s' * a + t' * s * b)
    (hne : t' * s ≠ t * s') : a = b := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (t' * s - t * s') * (a - b) = 0 by
    linear_combination h)).resolve_left
  exact sub_ne_zero.mpr hne

/-- Symmetric orthogonality and a nonzero cross term force opposite
ratios, including the projective boundary in the hypotheses. -/
theorem opposite_classes {t t' s s' a b : K}
    (h : t' * s * a + t * s' * b = t * s' * a + t' * s * b)
    (hne : t' * s ≠ t * s') (hzero : t' * s * a + t * s' * b = 0)
    (ha : a ≠ 0) : t' * s + t * s' = 0 := by
  have he := class_pairing h hne
  apply (mul_eq_zero.mp (show (t' * s + t * s') * a = 0 by
    linear_combination hzero + t * s' * he)).resolve_right
  exact ha

/-- Reduction of the two opposite-product equations against an exchanged
pair. The first conclusion keeps the denominator cleared. -/
theorem pair_constraints {p q t t' d d' X Y : K}
    (ht : t ≠ t') (hd : t * d = p) (hd' : t' * d' = p)
    (h : 1 + p * q + X * Y + t * q * Y + d * X = 0)
    (h' : 1 + p * q + X * Y + t' * q * Y + d' * X = 0) :
    t * t' * q * Y = p * X ∧
      1 + p * q + X * Y + (t + t') * q * Y = 0 := by
  have hx : t' * q * Y = d * X := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (t - t') * (t' * q * Y - d * X) = 0 by
      linear_combination t' * h - t' * h' - X * hd + X * hd')).resolve_left
    exact sub_ne_zero.mpr ht
  constructor
  · linear_combination t * hx + X * hd
  · linear_combination h + hx

/-- The diagonal product and one pivot with nonzero last coordinates
determine a candidate uniquely once its directed product is known. -/
theorem pivot_unique {a b u v u' v' r : K} (hr : r ≠ 0)
    (he : a + u = a + u')
    (h : (a + u) * (b + r * v) = -1)
    (h' : (a + u') * (b + r * v') = -1) :
    u = u' ∧ v = v' := by
  have hu := add_left_cancel he
  subst u'
  have hn : a + u ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  have hv := mul_left_cancel₀ hn (h.trans h'.symm)
  exact ⟨rfl, mul_left_cancel₀ hr (add_left_cancel hv)⟩

/-- First and second moments determine an unordered pair of vectors.
A single coordinate separating the original vectors determines the
same choice of order at all coordinates. -/
theorem recover_pair {I : Type*} (htwo : (2 : K) ≠ 0)
    {x y u v : I → K} (hxy : ∃ i, x i ≠ y i)
    (hs : ∀ i, x i + y i = u i + v i)
    (hq : ∀ i j, x i * x j + y i * y j = u i * u j + v i * v j) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  obtain ⟨i, hi⟩ := hxy
  have he : x i = u i ∨ x i = v i := by
    have h : 2 * ((x i - u i) * (x i - v i)) = 0 := by
      linear_combination hq i i + (x i - y i - u i - v i) * hs i
    exact or_iff_not_imp_left.mpr fun hn => sub_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left htwo)).resolve_left
        (sub_ne_zero.mpr hn))
  rcases he with he | he
  · have hf : y i = v i := by linear_combination hs i - he
    have hu : x = u := by
      funext j
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x i - y i) * (x j - u j) = 0 by
        linear_combination hq i j - y i * hs j - u j * he - v j * hf)).resolve_left
      exact sub_ne_zero.mpr hi
    exact Or.inl ⟨hu, funext fun j => by linear_combination hs j - congrFun hu j⟩
  · have hf : y i = u i := by linear_combination hs i - he
    have hv : x = v := by
      funext j
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x i - y i) * (x j - v j) = 0 by
        linear_combination hq i j - y i * hs j - v j * he - u j * hf)).resolve_left
      exact sub_ne_zero.mpr hi
    exact Or.inr ⟨hv, funext fun j => by linear_combination hs j - congrFun hv j⟩

end Sic4.Defect
