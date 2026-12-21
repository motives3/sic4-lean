import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recovering a common Frobenius orientation on a principal block.
The results concern the reciprocal off-diagonal entries of the scaled array. -/
namespace Sic4.SevenMark
variable {K : Type*} [Field K]

private theorem recover {a b x y u v : K} (hne : a ≠ b)
    (h : u+v=x+y) (g : a*u+b*v=a*x+b*y) : u=x ∧ v=y := by
  have e : u = x := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a-b)*(u-x)=0 by linear_combination g - b*h)).resolve_left
    exact sub_ne_zero.mpr hne
  exact ⟨e,add_left_cancel (e ▸ h : x+v=x+y)⟩

/-- Two fixed symmetric traces with distinct multipliers force the
same Frobenius behavior as the multipliers. -/
theorem two_marks (σ : K →+* K) {a b x y : K} (hne : a ≠ b)
    (h : σ (x+y)=x+y) (g : σ (a*x+b*y)=a*x+b*y) :
    (σ a = a → σ b = b → σ x = x ∧ σ y = y) ∧
    (σ a = b → σ b = a → σ x = y ∧ σ y = x) := by
  rw [map_add] at h
  rw [map_add,map_mul,map_mul] at g
  constructor
  · intro ea eb
    rw [ea,eb] at g
    exact recover hne h g
  · intro ea eb
    rw [ea,eb,add_comm (a*x)] at g
    rw [add_comm x] at h
    exact recover (Ne.symm hne) h g

/-- If the square of a symmetric trace is fixed, the second iterate
fixes the original phase, even when the first one reverses it. -/
theorem fixed_square (σ : K →+* K) {x y : K} (hxy : x*y=1)
    (ht : σ ((x+y)^2)=(x+y)^2) : σ (σ x) = x := by
  have hh : σ x * σ y = x*y := by rw [← map_mul, hxy,map_one]
  rw [map_pow,map_add] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
  · have m : (σ x-x)*(σ x-y) = 0 := by linear_combination (σ x)*h - hh
    rcases mul_eq_zero.mp m with e|e
    · rw [sub_eq_zero.mp e,sub_eq_zero.mp e]
    · have a := sub_eq_zero.mp e
      rw [a] at h ⊢
      linear_combination h
  · have m : (σ x+x)*(σ x+y) = 0 := by linear_combination (σ x)*h - hh
    rcases mul_eq_zero.mp m with e|e
    · have a := eq_neg_of_add_eq_zero_left e
      rw [a,map_neg,a,neg_neg]
    · have a := eq_neg_of_add_eq_zero_left e
      rw [a] at h ⊢
      rw [map_neg]
      linear_combination -h

/-- Finite-field specialization of the preceding implication. -/
theorem ninth_to_eighty_first (σ : K →+* K) (hp : ∀ t : K, σ t = t^9)
    {x y : K} (hxy : x*y=1) (ht : ((x+y)^2)^9=(x+y)^2) : x^81=x := by
  have h := fixed_square σ hxy (by rw [hp,ht])
  rw [hp,hp,← pow_mul] at h
  exact h

end Sic4.SevenMark
