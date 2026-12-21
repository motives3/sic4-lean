import Sic4.ReplayLinearDerive
import Sic4.ReplayLinearTarget

/-! # From integer recipe checks to all rational query evaluations -/
namespace Sic4.Anchor.Replay.Linear
open Data Elim Finset
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem targetTerm_ok (y : ℕ → ℝ) (k : ℕ) (a : ℤ) :
    Rep y (targetTerm k a)
      (∑ i : Fin 539, ((if k = i.val then a else 0 : ℤ) : ℝ) * parameterSum y i) := by
  by_cases hk : k < 539
  · rw [sum_eq_single_of_mem (⟨k,hk⟩ : Fin 539) (mem_univ _)]
    · simp only [targetTerm, if_pos hk, if_true, parameterSum, mul_add]
      refine (rep_atom y k a).plus ?_
      split
      · exact rep_atom y 539 a
      · split
        · exact rep_atom y 540 a
        · rw [mul_zero]
          exact rep_zero y
    · intro i _ h
      have hn : k ≠ i.val := by
        intro e
        exact h (Fin.ext e.symm)
      rw [if_neg hn, Int.cast_zero, zero_mul]
  · rw [targetTerm,if_neg hk,sum_eq_zero]
    · exact rep_zero y
    · intro i _
      rw [if_neg (show k ≠ i.val by omega),Int.cast_zero,zero_mul]

private theorem targetTerms_ok (y : ℕ → ℝ) (n z : ℕ) :
    Rep y (targetTerms n z)
      (∑ i : Fin 539, (atPosition i n z : ℝ) * parameterSum y i) := by
  induction n generalizing z with
  | zero =>
    simp only [atPosition, Int.cast_zero, zero_mul, sum_const_zero]
    exact rep_zero y
  | succ n ih =>
    simp only [targetTerms, atPosition, Int.cast_add, add_mul, sum_add_distrib]
    exact (targetTerm_ok y _ _).plus (ih _)

private theorem target_ok (y : ℕ → ℝ) (z : ℕ) :
    Rep y (target z)
      (∑ i, ((Data.decode z).coeff i : ℝ) * parameterSum y i) :=
  targetTerms_ok y _ _

theorem row_eval (x : ℕ → ℝ) (hz : ∀ i < 17937, Rep (x ∘ graphID) (cached i) 0)
    (q : ℕ) (hc : finalTest q = true) :
    Real.sqrt (Data.decode (rowNumber q)).rad * value x (raw q) =
      (Data.decode (rowNumber q)).eval (parameterSum (x ∘ graphID)) := by
  let r := Data.decode (rowNumber q)
  have he := ((rep_pack (x ∘ graphID) (rawCode q)).times (r.den : ℤ)).plus
    ((target_ok (x ∘ graphID) (rowNumber q)).times (-1))
  have hm := verify_zero (z:=finalCode q) hz he hc
  change ((r.den:ℤ):ℝ) * value (x ∘ graphID) (sparse (rawCode q)) + ((-1:ℤ):ℝ) *
    (∑ i, (r.coeff i : ℝ) * parameterSum (x ∘ graphID) i) = 0 at hm
  rw [← original_value, Int.cast_natCast, Int.cast_neg, Int.cast_one, neg_one_mul,
    ← sub_eq_add_neg, sub_eq_zero] at hm
  have hp : 0 < r.den := Nat.zero_lt_succ _
  have hn : (r.den : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change Real.sqrt r.rad * value x (original (rawCode q)) =
    r.eval (parameterSum (x ∘ graphID))
  rw [Round.Row.eval, ← hm, eq_div_iff hn]
  ring

theorem reduce_of_checks (x : ℕ → ℝ) (hz : ∀ i : Fin 8194, value x (start i.val) = 0)
    (ht : Holds test 0 17937) (hq : Holds finalTest 0 11792) :
    ∃ w : Fin 539 → ℝ, ∀ k : Fin 11792,
      Real.sqrt (Data.decode (rowNumber k.val)).rad * value x (raw k.val) =
        (Data.decode (rowNumber k.val)).eval w :=
  ⟨parameterSum (x ∘ graphID), fun k =>
    row_eval x (all_vanish x hz ht) k.val (hq k.val (Nat.zero_le _) k.isLt)⟩

end Sic4.Anchor.Replay.Linear
