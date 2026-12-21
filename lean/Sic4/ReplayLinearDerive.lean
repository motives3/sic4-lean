import Sic4.ReplayLinearSpan
import Sic4.ReplayLinearSound

/-!
# Each line of the triangular record follows from earlier lines

Every coefficient in a recipe multiplies an earlier row. Out-of-range
references contribute zero, so an accepted record cannot use a cyclic
dependency or a later equation as a premise.
-/
namespace Sic4.Anchor.Replay.Linear
open Elim
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {x : ℕ → ℝ} {n : ℕ}

private theorem rep_comb (h : ∀ i < n, Rep x (cached i) 0) (m z : ℕ) :
    Rep x (Linear.combination n m z) 0 := by
  induction m generalizing z with
  | zero => exact rep_zero x
  | succ m ih =>
    have u : Rep x (prior n (z % 32768)) 0 := by
      rw [prior]
      split
      · exact h _ ‹_›
      · exact rep_zero x
    rw [Linear.combination]
    simpa only [mul_zero,add_zero] using
      (u.times (signed (z >>> 15))).plus (ih (z >>> 58))

theorem verify_zero {s : Score} {v : ℝ} {z : ℕ}
    (h : ∀ i < n, Rep x (cached i) 0) (hs : Rep x s v) (hv : verify n s z = true) :
    v = 0 := by
  have ht := ((hs.times (factor z)).plus
    (rep_comb h ((z >>> 24) % 2048) (z >>> 35))).check hv
  rw [add_zero] at ht
  have hp : (0 : ℤ) < factor z := by unfold factor; omega
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hp.ne')

theorem all_vanish (x : ℕ → ℝ)
    (hz : ∀ i : Fin 8194, value x (start i.val) = 0)
    (ht : Holds test 0 17937) :
    ∀ i < 17937, Rep (x ∘ graphID) (cached i) 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e := ht i (Nat.zero_le i) hi
    rw [test, Bool.and_eq_true_iff, decide_eq_true_eq] at e
    have s := rep_pack (x ∘ graphID) (bank i)
    rw [← e.1] at s
    by_cases h : i < 8194
    · have h₀ := hz ⟨i,h⟩
      change value x (original (startCode i)) = 0 at h₀
      rw [original_value] at h₀
      rw [bank, if_pos h, h₀] at s
      exact s
    · have t := e.2
      rw [if_neg h] at t
      have g := verify_zero (n:=i) (fun j hj => ih j hj (hj.trans hi)) s t
      rwa [g] at s

end Sic4.Anchor.Replay.Linear
