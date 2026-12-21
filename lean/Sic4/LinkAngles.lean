import Sic4.LinkCounts
import Mathlib.Data.Complex.Basic

/-! Local constraints for a triangle of unit phases with product one. -/

namespace Sic4.Link

theorem link_gap : g ≠ 0 ∧ g ≠ 1 :=
  ⟨g_pos.ne', g_lt_one.ne⟩

private theorem product_real (z w v : ℂ) (nv : Complex.normSq v = 1)
    (prod : z * w * v = 1) : v.re = z.re * w.re - z.im * w.im := by
  have e : z * w = star v := by
    calc
      z * w = z * w * (v * star v) := by
        rw [Complex.star_def, Complex.mul_conj, nv, Complex.ofReal_one, mul_one]
      _ = star v := by rw [← mul_assoc, prod, one_mul]
  rw [← Complex.mul_re, e, Complex.star_def, Complex.conj_re]

theorem link_one (z w v : ℂ) (nz : Complex.normSq z = 1)
    (_nw : Complex.normSq w = 1) (nv : Complex.normSq v = 1)
    (prod : z * w * v = 1) (hz : z.re = 1) : w.re = v.re := by
  rw [Complex.normSq_apply, hz] at nz
  have iz : z.im = 0 := sq_eq_zero_iff.mp (by nlinarith)
  rw [product_real z w v nv prod, hz, iz, zero_mul, sub_zero, one_mul]

private theorem equal_real (z w v : ℂ) (nz : Complex.normSq z = 1)
    (nw : Complex.normSq w = 1) (nv : Complex.normSq v = 1)
    (prod : z * w * v = 1) (eq : z.re = w.re) :
    v.re = 1 ∨ v.re = 2 * z.re ^ 2 - 1 := by
  rw [Complex.normSq_apply] at nz nw
  rw [← eq] at nw
  rw [product_real z w v nv prod, ← eq]
  have h : w.im ^ 2 = z.im ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · right
    rw [e]
    nlinarith
  · left
    rw [e]
    nlinarith

theorem link_angles (z w v : ℂ) (nz : Complex.normSq z = 1)
    (nw : Complex.normSq w = 1) (nv : Complex.normSq v = 1)
    (prod : z * w * v = 1)
    (_pz : palette z.re) (_pw : palette w.re) (pv : palette v.re) :
    (z.re = g → w.re = g → v.re = 1) ∧ (z.re = 0 → w.re = 0 → v.re = 1) := by
  have bound : 3 / 5 < g := by
    by_contra! h
    nlinarith [g_sq, mul_le_mul_of_nonneg_left h g_pos.le]
  constructor
  · intro hz hw
    rcases equal_real z w v nz nw nv prod (hz.trans hw.symm) with h|h
    · exact h
    rw [hz, g_sq] at h
    rw [h] at pv ⊢
    rcases pv with p|p|p|p <;> nlinarith [g_sq]
  · intro hz hw
    rcases equal_real z w v nz nw nv prod (hz.trans hw.symm) with h|h
    · exact h
    rw [hz] at h
    rw [h] at pv ⊢
    rcases pv with p|p|p|p <;> nlinarith [g_pos, g_lt_one]

end Sic4.Link
