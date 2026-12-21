import Sic4.DyadicSevenData
import Sic4.DyadicSevenSum
import Sic4.DyadicSevenEval
import Sic4.DyadicSevenPivot

/-! A seven-label obstruction for arbitrary pole orders. -/
namespace Sic4.Dyadic
open Matrix

/-- A rank-four matrix with the reciprocal normalization admits no such
seven labels. Only the six unmarked labels and their common mark are used. -/
theorem seven_excluded : SevenExcluded := by
  intro R F K _ _ _ _ _ _ φ f ker units inj T q rk h
  have nq : f q ≠ 0 := by
    intro w
    have e : q = 0 := inj (w.trans (map_zero f).symm)
    exact one_ne_zero (α := F) (h.unity.symm.trans (by rw [e,map_zero]))
  have square : f q ^ 2 = 5 := by rw [← map_pow,h.sq,map_ofNat]
  let H := Matrix.of fun i j => f q * T (h.z i) (h.z j) - 1
  have diag (i) : H i i = 4 := by
    rw [show H i i = f q * T (h.z i) (h.z i) - 1 from rfl,h.diag,← sq,square]
    ring
  obtain ⟨⟨x,hx,nx⟩,k1,hk1,_⟩ :=
    seven_contacts h units 0 1 (by decide) h.α h.vanish.1 h.bc
  obtain ⟨⟨y,hy,ny⟩,k2,hk2,_⟩ :=
    seven_contacts h units 1 2 (by decide) h.β h.vanish.2.1 h.cd
  obtain ⟨⟨z,hz,_⟩,k3,hk3,r3⟩ :=
    seven_contacts h units 0 2 (by decide) h.γ h.vanish.2.2 h.bd
  obtain ⟨P,ip,red,deep⟩ := seven_pivot φ f units H diag h.α h.β h.γ h.δ
    h.nz h.vanish h.link h.deep ⟨x,y,z,hx,hy,hz,nx,ny⟩ ⟨k1,k3,k2,hk1,hk3,hk2,r3⟩
  choose x' y' e g t using seven_first h ker units
  let X := Matrix.of x'
  let Y := Matrix.of fun j i => y' i j
  let D := X * P * Y
  have entry (i j) : f (4 * D i j) = f q * T (h.e i) (h.e j) - 1 :=
    seven_eval f T rk h.a (f q) nq (h.diag h.a) h.e h.z h.me h.mz X Y P e
       (fun i j => g j i) ip i j
  have diagD (i) : D i i = 1 := by
    have n4 : (4:R) ≠ 0 := by
      rw [show (4:R) = 2*2 by ring]
      exact mul_ne_zero two_ne_zero two_ne_zero
    apply mul_left_cancel₀ n4
    apply inj
    rw [entry,h.diag,← sq,square,mul_one,map_ofNat]
    ring
  have rev (i j) (ne : i ≠ j) : D i j + D j i + 4 * D i j * D j i = 1 := by
    have op := h.opp _ _ (fun he => ne (h.ie he))
    have cross : (4 * D i j + 1) * (4 * D j i + 1) = q ^ 2 := by
      apply inj
      rw [map_mul,map_add,map_add,map_one,entry,entry,sub_add_cancel,sub_add_cancel,map_pow]
      linear_combination (f q)^2 * op
    rw [h.sq] at cross
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:R) ≠ 0) two_ne_zero)
    linear_combination cross
  exact seven_sum_impossible φ ker D X Y P diagD rev rfl red t deep

end Sic4.Dyadic
