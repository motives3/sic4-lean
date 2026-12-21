import Sic4.TernaryFourier

/-! Linearized path equations in Fourier coordinates.
The row sums remove diagonal infinitesimal similarities. -/
noncomputable section
namespace Sic4.Walsh
open Finset

variable {F : Type} [Field F] {i : F} {C : Site → Site → F}

def BlockInjective (i : F) (C : Site → Site → F) : Prop :=
  ∀ (k : Site) (v : Site → F),
    (∀ t, ∑ u, (C u t + phaseChar i k (t-u) * C (t-u) t) * v u = v t) →
    (∀ t, v (-t) + phaseChar i k (-t) * v t = 0) →
    (∑ t, v t = 0) → ∀ t, v t = 0

private def coeff (i : F) (k : Site) (h : Site → Site → F) (u : Site) : F :=
  ∑ x, phaseChar i k (-x) * h x (x+u)

private theorem shifted (hi : i ^ 2 = -1) (k : Site) (h : Site → Site → F)
    (u t : Site) :
    ∑ x, phaseChar i k (-x) * h (x+u) (x+t) =
      phaseChar i k u * coeff i k h (t-u) := by
  unfold coeff
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ ?_
  intro x
  change _ = phaseChar i k u * (phaseChar i k (-(x+u)) * h (x+u) (x+u+(t-u)))
  rw [← mul_assoc,← phaseChar_add hi, show u + -(x+u) = -x by abel,
    show x+u+(t-u) = x+t by abel]

private theorem skew_coeff (hi : i ^ 2 = -1) (k : Site) {h : Site → Site → F}
    (skew : ∀ x y, h x y + h y x = 0) (t : Site) :
    coeff i k h (-t) + phaseChar i k (-t) * coeff i k h t = 0 := by
  have e := shifted hi k h (-t) 0
  rw [zero_sub,neg_neg] at e
  rw [← e]
  unfold coeff
  rw [← sum_add_distrib]
  exact sum_eq_zero fun x _ => by rw [add_zero,← mul_add,skew,mul_zero]

private theorem total_coeff (i : F) (k : Site) {h : Site → Site → F}
    (rows : ∀ x, ∑ y, h x y = 0) : ∑ u, coeff i k h u = 0 := by
  unfold coeff
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [← mul_sum,show ∑ u, h x (x+u) = ∑ y, h x y from Equiv.sum_comp (Equiv.addLeft x) (h x),
    rows,mul_zero]

private theorem path_coeff (hi : i ^ 2 = -1) (k : Site) {h : Site → Site → F}
    (weight : ∀ t, ∑ u, C u t = 1)
    (paths : ∀ x t, ∑ u, C u t * (h x (x+u) + h (x+u) (x+t) - h x (x+t)) = 0)
    (t : Site) :
    ∑ u, (C u t + phaseChar i k (t-u) * C (t-u) t) * coeff i k h u = coeff i k h t := by
  have hp (x : Site) :
      ∑ u, C u t * (h x (x+u) + h (x+u) (x+t)) = h x (x+t) := by
    have e := paths x t
    simp only [mul_sub,sum_sub_distrib,← sum_mul,weight,one_mul] at e
    exact sub_eq_zero.mp e
  have shift : ∑ u, phaseChar i k (t-u) * C (t-u) t * coeff i k h u =
      ∑ u, C u t * (phaseChar i k u * coeff i k h (t-u)) := by
    refine Fintype.sum_equiv (Equiv.subLeft t) _ _ ?_
    intro u
    change _ = C (t-u) t * (phaseChar i k (t-u) * coeff i k h (t-(t-u)))
    rw [sub_sub_cancel,mul_comm (phaseChar _ _ _),mul_assoc]
  simp only [add_mul,sum_add_distrib,shift]
  simp only [← shifted hi]
  simp only [coeff,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← hp x,mul_sum]
  apply sum_congr rfl
  intro u _
  ring

variable [CharP F 3]

private theorem gauge_fixed {h : Site → Site → F}
    (skew : ∀ x y, h x y + h y x = 0) :
    ∃ b : Site → Site → F, (∀ x y, b x y + b y x = 0) ∧ (∀ x, ∑ y, b x y = 0) ∧
      ∀ x z y, b x z + b z y - b x y = h x z + h z y - h x y := by
  let r (x) := ∑ y, h x y
  have two : (2:F) ≠ 0 := by
    have e : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
    intro w
    exact one_ne_zero (show (1:F) = 0 by linear_combination e - w)
  have total : ∑ x, r x = 0 := by
    apply mul_left_cancel₀ two
    rw [two_mul,mul_zero]
    unfold r
    conv => lhs; rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro x _
    rw [← sum_add_distrib]
    exact sum_eq_zero fun y _ => skew x y
  have card : (Fintype.card Site : F) = 1 := by
    have e : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
    rw [show Fintype.card Site = 16 by decide,Nat.cast_ofNat]
    linear_combination 5 * e
  refine ⟨fun x y => h x y - r x + r y,fun x y => ?_,fun x => ?_,fun x z y => ?_⟩
  · linear_combination skew x y
  · rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,card,
      one_mul,total,add_zero]
    exact sub_self _
  · ring

theorem block_rigidity (hi : i ^ 2 = -1) (test : BlockInjective i C)
    (weight : ∀ t, ∑ u, C u t = 1)
    (h : Site → Site → F) (skew : ∀ x y, h x y + h y x = 0)
    (paths : ∀ x t, ∑ u, C u t * (h x (x+u) + h (x+u) (x+t) - h x (x+t)) = 0) :
    ∀ x z y, h x z + h z y = h x y := by
  obtain ⟨b,bs,rows,delta⟩ := gauge_fixed skew
  have bp (x t : Site) :
      ∑ u, C u t * (b x (x+u) + b (x+u) (x+t) - b x (x+t)) = 0 := by
    simp only [delta,paths]
  have zero (k t) : coeff i k b t = 0 :=
    test k (coeff i k b) (path_coeff hi k weight bp) (skew_coeff hi k bs)
      (total_coeff i k rows) t
  have bz (x y) : b x y = 0 := by
    have e := phaseChar_inj hi (fun a => b a (a+(y-x))) (fun k => zero k (y-x)) x
    rwa [add_sub_cancel] at e
  intro x z y
  rw [← sub_eq_zero,← delta,bz,bz,bz,zero_add,sub_zero]

end Sic4.Walsh
