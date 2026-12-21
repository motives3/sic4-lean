import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A degree bound from the size of the box of divisors of a monomial. -/
namespace Sic4.SIC
open Finset

variable {E : Type}

/-- Among exponents of given sum and a common upper bound b, filling one
position at a time minimizes the number of divisors. -/
theorem divisor_concentration (m : E → ℕ) {b : ℕ} (pos : 0 < b)
    (cap : ∀ e, m e ≤ b) (s : Finset E) :
    ∃ k r : ℕ, r < b ∧ (∑ e ∈ s, m e) = b*k + r ∧
      (b+1)^k * (r+1) ≤ ∏ e ∈ s, (m e+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,pos,by simp,by simp⟩
  | @insert e s he ih =>
    obtain ⟨k,r,hr,hs,hp⟩ := ih
    rw [sum_insert he,prod_insert he,hs]
    have h := cap e
    by_cases small : m e + r < b
    · refine ⟨k,m e+r,small,by omega,?_⟩
      calc
        _ ≤ (b+1)^k * ((m e+1)*(r+1)) :=
          Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (m e*r)])
        _ = (m e+1)*((b+1)^k*(r+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    · let u := m e + r - b
      have hu : b + u = m e + r := by unfold u; omega
      have split : (b+1)*(u+1) ≤ (m e+1)*(r+1) := by
        have h₁ : b = r+(b-r) := by omega
        have h₂ : m e = u+(b-r) := by omega
        have h₃ : u*(b-r) ≤ r*(b-r) := Nat.mul_le_mul_right _ (by omega)
        nlinarith [congrArg (fun z => z*u) h₁,congrArg (fun z => z*r) h₂]
      refine ⟨k+1,u,by omega,by rw [Nat.mul_succ]; omega,?_⟩
      calc
        _ = (b+1)^k * ((b+1)*(u+1)) := by rw [pow_succ,mul_assoc]
        _ ≤ (b+1)^k * ((m e+1)*(r+1)) := Nat.mul_le_mul_left _ split
        _ = (m e+1)*((b+1)^k*(r+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hp

variable [Fintype E]

/-- At degree 2662, even four full exponents and the remainder 422
give more than twice 16! divisors. -/
theorem degree_of_product (m : E → ℕ) (cap : ∀ e, m e ≤ 560)
    (bound : ∏ e, (m e+1) ≤ 2 * Nat.factorial 16) : ∑ e, m e ≤ 2661 := by
  obtain ⟨k,r,hr,h,lo⟩ := divisor_concentration m (by decide : 0 < 560) cap univ
  rw [h]
  have budget := lo.trans bound
  have hk : k < 5 := by
    by_contra! h5
    have le := (Nat.pow_le_pow_right (by decide : 0 < 561) h5).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos r)).trans budget)
    exact (by decide : ¬ 561^5 ≤ 2 * Nat.factorial 16) le
  by_cases eq : k = 4
  · subst k
    have lt : r < 422 := by
      by_contra! h422
      have le := (Nat.mul_le_mul_left (561^4) (Nat.succ_le_succ h422)).trans budget
      exact (by decide : ¬ 561^4 * 423 ≤ 2 * Nat.factorial 16) le
    omega
  · omega

/-- Count the exponents reaching any prescribed threshold. -/
theorem product_threshold (m : E → ℕ) (n : ℕ) :
    (n+1)^(univ.filter (fun e => n ≤ m e)).card ≤ ∏ e, (m e+1) := by
  rw [← prod_const, prod_filter]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro e _
  split <;> omega

theorem support_of_product (m : E → ℕ) (bound : ∏ e, (m e+1) ≤ 2 * Nat.factorial 16) :
    (univ.filter (fun e => 0 < m e)).card ≤ 45 := by
  by_contra! h
  have le := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    ((product_threshold m 1).trans bound)
  exact (by decide : ¬ 2^46 ≤ 2 * Nat.factorial 16) le

end Sic4.SIC
