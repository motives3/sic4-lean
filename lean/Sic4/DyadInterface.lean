import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Push

/-! Contact parameters on two successive nonempty bypass sets. -/

namespace Sic4.DyadSplit

/-- The two interface equations force constant normalized contact
parameters on one side, allowing zero contacts on either side. -/
theorem uniform_interface {ι F : Type} [Field F] {A B : Set ι}
    (a : A.Nonempty) (b : B.Nonempty) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0)
    (I O : ι → F) (ex : ∀ x ∈ A, I x * O x = 0) (ey : ∀ y ∈ B, I y * O y = 0)
    (h : ∀ x ∈ A, ∀ y ∈ B, (1 + p * I y - O x / q) * (1 + O y * I x) = 0) :
    (∀ x ∈ A, ∀ y ∈ A, I x = I y ∧ O x = O y) ∨
    (∀ x ∈ B, ∀ y ∈ B, I x = I y ∧ O x = O y) := by
  have first (x) (hx : x ∈ A) (y) (hy : y ∈ B) (e : I x = 0 ∨ O y = 0) :
      O x / q = 1 + p * I y := by
    have t := h x hx y hy
    rw [mul_eq_zero.mpr e.symm, add_zero, mul_one] at t
    exact (sub_eq_zero.mp t).symm
  have second (x) (hx : x ∈ A) (y) (hy : y ∈ B) (ox : O x = 0) (iy : I y = 0) :
      O y * I x = -1 := by
    have t := h x hx y hy
    rw [ox, iy, mul_zero, add_zero, zero_div, sub_zero, one_mul] at t
    exact eq_neg_of_add_eq_zero_right t
  by_cases ia : ∀ x ∈ A, I x = 0
  · left
    obtain ⟨z,hz⟩ := b
    have eq (x) (hx : x ∈ A) := first x hx z hz (Or.inl (ia x hx))
    intro x hx y hy
    exact ⟨(ia x hx).trans (ia y hy).symm, (div_left_inj' hq).mp ((eq x hx).trans (eq y hy).symm)⟩
  by_cases ob : ∀ y ∈ B, O y = 0
  · right
    obtain ⟨z,hz⟩ := a
    have eq (x) (hx : x ∈ B) := first z hz x hx (Or.inr (ob x hx))
    intro x hx y hy
    exact ⟨mul_left_cancel₀ hp (add_left_cancel ((eq x hx).symm.trans (eq y hy))),
      (ob x hx).trans (ob y hy).symm⟩
  push_neg at ia ob
  obtain ⟨u,hu,iu⟩ := ia
  obtain ⟨v,hv,ov⟩ := ob
  have ou := (mul_eq_zero.mp (ex u hu)).resolve_left iu
  have iv := (mul_eq_zero.mp (ey v hv)).resolve_right ov
  -- A zero outgoing contact in B fixes every outgoing contact in A.
  by_cases zero : ∃ z ∈ B, O z = 0
  · left
    obtain ⟨z,hz,oz⟩ := zero
    have oa (x) (hx : x ∈ A) : O x = 0 := by
      rw [← ou]
      exact (div_left_inj' hq).mp ((first x hx z hz (Or.inr oz)).trans
        (first u hu z hz (Or.inr oz)).symm)
    have eq (x) (hx : x ∈ A) := second x hx v hv (oa x hx) iv
    intro x hx y hy
    exact ⟨mul_left_cancel₀ ov ((eq x hx).trans (eq y hy).symm), (oa x hx).trans (oa y hy).symm⟩
  · right
    have ib (x) (hx : x ∈ B) : I x = 0 :=
      (mul_eq_zero.mp (ey x hx)).resolve_right fun ox => zero ⟨x,hx,ox⟩
    have eq (x) (hx : x ∈ B) := second u hu x hx ou (ib x hx)
    intro x hx y hy
    exact ⟨(ib x hx).trans (ib y hy).symm, mul_right_cancel₀ iu ((eq x hx).trans (eq y hy).symm)⟩

end Sic4.DyadSplit
