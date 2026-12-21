import Sic4.AnchorMeasureFormula

/-!
# Triangular accumulation of a diagonal measurement

Symmetry of the request table makes a pair of entries off the diagonal
contribute two copies of the lower-triangular term.
-/
namespace Sic4.Anchor.Measure
open Data Finset Columns

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def stripe (q : ℕ → ℤ) (b : Fin 12) (i : Fin (Pivots.extra b)) (r : Fin (size b)) : ℤ :=
  weight b i r * (weight b i r * q (request b r r) + 2 *
    sumZ (fun s : Fin r.val =>
      let t := Fin.castLE r.isLt.le s
      weight b i t * q (request b r t)))

private theorem below {n : ℕ} (r : Fin n) (f : Fin n → ℤ) :
    (∑ s : Fin r.val, f (Fin.castLE r.isLt.le s)) =
      ∑ s, if s < r then f s else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun s _ => Fin.castLE r.isLt.le s) ?_ ?_ ?_ ?_
  · intro s _
    exact mem_filter.mpr ⟨mem_univ _,s.isLt⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (@Fin.val n) hab)
  · intro s hs
    exact ⟨⟨s.val,(mem_filter.mp hs).2⟩,mem_univ _,rfl⟩
  · intro s _
    rfl

private theorem triangle {n : ℕ} (g : Fin n → Fin n → ℤ)
    (sym : ∀ i j, g i j = g j i) :
    (∑ r, (g r r + 2 * ∑ s : Fin r.val, g r (Fin.castLE r.isLt.le s))) =
      ∑ r, ∑ s, g r s := by
  let L (r s : Fin n) := if s < r then g r s else 0
  have split (r s : Fin n) : g r s = (if r = s then g r r else 0) + L r s + L s r := by
    rcases lt_trichotomy r s with h|h|h
    · simp [L,h,h.ne,not_lt.mpr h.le,sym r s]
    · subst s; simp [L]
    · simp [L,h,h.ne',not_lt.mpr h.le]
  have row (r : Fin n) : (∑ s, g r s) = g r r + (∑ s, L r s) + ∑ s, L s r := by
    rw [sum_congr rfl (fun s _ => split r s)]
    simp [sum_add_distrib]
  simp only [row,below,sum_add_distrib,← mul_sum]
  have tr : (∑ r, ∑ s, L s r) = ∑ r, ∑ s, L r s := sum_comm
  rw [tr,two_mul]
  simp only [L,add_assoc]

theorem stripe_sum (q : ℕ → ℤ) (b : Fin 12) (i : Fin (Pivots.extra b))
    (sym : ∀ r s, request b r s = request b s r) :
    Columns.sumZ (stripe q b i) = total q b i := by
  let g (r s : Fin (size b)) := weight b i r * (weight b i s * q (request b r s))
  have h (r s) : g r s = g s r := by
    unfold g
    rw [sym r s,mul_left_comm]
  simp only [stripe,total,sumZ_eq,mul_add,mul_sum]
  refine Eq.trans ?_ (triangle g h)
  refine sum_congr rfl fun r _ => ?_
  unfold g
  simp only [mul_left_comm (weight b i r) (2:ℤ),mul_sum]

end Sic4.Anchor.Measure
