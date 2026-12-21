import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Integer bounds for face counts from local incidence inequalities. -/
namespace Sic4.TriangleCount
open Finset

variable {T E : Type*} [Fintype T] [Fintype E]

/-- Rows are faces, columns are edges. An entry counts incidences.
The local bound is the sum of column degrees on one row. -/
theorem incidence (m : T → E → ℕ) {r b : ℕ}
    (size : ∀ t, ∑ e, m t e = r)
    (localBound : ∀ t, ∑ e, m t e * (∑ u, m u e) ≤ b)
    (k : ℕ) :
    (2*k+1)*(Fintype.card T*r) ≤ Fintype.card T*b + Fintype.card E*(k*(k+1)) := by
  let d : E → ℕ := fun e => ∑ t, m t e
  have total : ∑ e, d e = Fintype.card T*r := by
    unfold d
    rw [sum_comm]
    simp [size]
  have squares : ∑ e, (d e)^2 ≤ Fintype.card T*b := by
    calc
      _ = ∑ e, ∑ t, m t e * d e := by simp only [← sum_mul, d, sq]
      _ = ∑ t, ∑ e, m t e * d e := sum_comm
      _ ≤ ∑ _t : T, b := sum_le_sum fun t _ => localBound t
      _ = _ := by simp
  have each (e : E) : (2*k+1)*d e ≤ (d e)^2 + k*(k+1) := by
    rcases Nat.lt_or_ge k (d e) with h|h
    · have h' : k+1 ≤ d e := h
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h'
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
  have bound := sum_le_sum (s := (univ : Finset E)) (fun e _ => each e)
  rw [← mul_sum, total, sum_add_distrib, sum_const, card_univ] at bound
  simp at bound
  exact bound.trans (Nat.add_le_add_right squares _)

/-- The 120 pair degrees on sixteen labels. -/
theorem triples (m : T → E → ℕ) (n : Fintype.card E = 120)
    (size : ∀ t, ∑ e, m t e = 3)
    (localBound : ∀ t, ∑ e, m t e * (∑ u, m u e) ≤ 16) :
    Fintype.card T ≤ 211 := by
  have h := incidence m size localBound 5
  rw [n] at h
  omega

/-- In a triangle-free link the endpoint degrees on each edge sum
to at most the number of vertices. -/
theorem link (m : T → E → ℕ) (n : Fintype.card E = 15)
    (size : ∀ t, ∑ e, m t e = 2)
    (localBound : ∀ t, ∑ e, m t e * (∑ u, m u e) ≤ 15) :
    Fintype.card T ≤ 56 := by
  have h := incidence m size localBound 7
  rw [n] at h
  omega

end Sic4.TriangleCount
