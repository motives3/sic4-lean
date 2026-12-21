import Sic4.LinkScore

/-! The cubic weight on an allowed edge and the size of its support at a mark. -/

namespace Sic4.Link
open Finset

private theorem palette_cube {t : ℝ} (h : palette t) :
    t^3 = g*t^2 + g*t - g^2 + g^2 * (if t = 0 then 1 else 0) +
      (1-g)^2 * (if t = 1 then 1 else 0) := by
  by_cases z : t = 0
  · rw [z,if_pos rfl,if_neg zero_ne_one]
    ring
  by_cases o : t = 1
  · rw [o,if_neg one_ne_zero,if_pos rfl]
    ring
  rw [if_neg z,if_neg o]
  rcases h with e|e|e|e
  · exact (o e).elim
  · exact (z e).elim
  · rw [e]
    ring
  · linear_combination (t-g)*e

theorem allowed_weight {S : SIC} {a b : Label} (ab : a ≠ b) (h : allowed S a b) :
    weight S a b = 3 * (Real.sqrt 5 - 2) := by
  obtain ⟨one,zero⟩ := palette_counts _ _ (away_card a b ab) h
    (sum_x S a b ab) (sum_x_sq S a b ab)
  unfold weight cubic
  rw [sum_congr rfl (fun i hi => palette_cube (h i hi))]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_x_sq S a b ab, sum_x S a b ab,
    sum_const, away_card a b ab, nsmul_eq_mul, sum_boole, one, zero]
  unfold g
  push_cast
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem card_three {S : SIC} {a : Label}
    (h : ∀ b, a ≠ b → weight S a b ≠ 0 → allowed S a b)
    (s : (∑ b ∈ univ.erase a, weight S a b) = total) :
    ((univ.erase a).filter (fun b => weight S a b ≠ 0)).card = 3 := by
  let r := 3 * (Real.sqrt 5 - 2)
  have nz : r ≠ 0 := by
    unfold r
    have q : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have eq (b : Label) (hb : b ∈ univ.erase a) :
      weight S a b = if weight S a b ≠ 0 then r else 0 := by
    have ab := (mem_erase.mp hb).1.symm
    split
    · exact allowed_weight ab (h b ab ‹_›)
    · exact not_ne_iff.mp ‹_›
  rw [sum_congr rfl eq, ← sum_filter, sum_const, nsmul_eq_mul,
    show total = 3*r by unfold total r; ring] at s
  exact_mod_cast mul_right_cancel₀ nz s

end Sic4.Link
