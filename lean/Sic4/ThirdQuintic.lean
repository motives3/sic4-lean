import Sic4.ThirdOrbit
import Sic4.ThirdElimination
import Sic4.ThirdPartition

/-! The orbit polynomial as a factorization, allowing repeated phases. -/

noncomputable section
namespace Sic4

set_option maxHeartbeats 1500000 in
private theorem factorFive (a b c d e q X : ℂ)
    (ha : a * star a = 1) (hb : b * star b = 1) (hc : c * star c = 1)
    (hd : d * star d = 1) (he : e * star e = 1)
    (hq : q^2 = 5) (realq : star q = q)
    (s1 : a + (b + (c + (d + e))) = q)
    (s2 : a^2 + (b^2 + (c^2 + (d^2 + e^2))) = 1) :
    (X-a)*((X-b)*((X-c)*((X-d)*(X-e)))) =
      thirdPoly q (a*(b*(c*(d*e)))) X := by
  let k := b*c*d*e
  let l := b+c+d+e
  let m := b*c+b*d+b*e+c*d+c*e+d*e
  let n := b*c*d+b*c*e+b*d*e+c*d*e
  have E1 : a+l=q := by dsimp [l]; linear_combination s1
  have E2 : a*l+m=2 := by
    dsimp [l,m]
    linear_combination ((a+b+c+d+e+q) * s1 + hq - s2)/2
  have L : k * star l = n := by
    unfold k l n
    simp only [star_add]
    linear_combination c*d*e*hb + b*d*e*hc + b*c*e*hd + b*c*d*he
  have M : k * star m = m := by
    unfold k m
    simp only [star_add, star_mul]
    linear_combination
      (c*d*e*(star c+star d+star e))*hb + (d*e+b*d*e*(star d+star e))*hc +
      (c*e+b*e+b*c*e*star e)*hd + (c*d+b*d+b*c)*he
  have E4 : a*n+k=q*(a*k) := by
    have r := congrArg star E1
    rw [star_add, realq] at r
    linear_combination a*k*r - k*ha - a*L
  have E3 : a*m+n=2*(a*k) := by
    have r := congrArg star E2
    rw [star_add, star_mul, star_ofNat] at r
    linear_combination a*k*r - k*star l*ha - L - a*M
  unfold thirdPoly
  dsimp [l,m,n,k] at E1 E2 E3 E4
  linear_combination -X^4*E1 + X^3*E2 - X^2*E3 + X*E4

theorem five_factorization (t : Finset Label) (z : Label → ℂ) (q : ℂ)
    (ht : t.card = 5) (hq : q^2 = 5) (realq : star q = q)
    (hu : ∀ i ∈ t, Complex.normSq (z i) = 1)
    (hs : (∑ i ∈ t, z i) = q) (hs2 : (∑ i ∈ t, z i ^ 2) = 1)
    (X : ℂ) :
    (∏ i ∈ t, (X - z i)) = thirdPoly q (∏ i ∈ t, z i) X := by
  have u (i : Label) (hi : i ∈ t) : z i * star (z i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu i hi, Complex.ofReal_one]
  obtain ⟨a,s,ha,rfl,hs4⟩ := Finset.card_eq_succ.mp ht
  obtain ⟨b,c,d,e,hbc,hbd,hbe,hcd,hce,hde,rfl⟩ := Finset.card_eq_four.mp hs4
  simp [ha,hbc,hbd,hbe,hcd,hce,hde] at hs hs2 ⊢
  exact factorFive _ _ _ _ _ q X (u a (by simp)) (u b (by simp)) (u c (by simp))
    (u d (by simp)) (u e (by simp)) hq realq hs hs2

namespace SIC

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} {a : Label}

theorem ThirdData.five (d : S.ThirdData W σ a) (ho : orderOf σ = 3) :
    (thirdReps σ).card = 5 ∧ a ∉ thirdReps σ ∧
    (∀ i ∈ thirdReps σ, Complex.normSq (S.phase W i) = 1) ∧
    (∑ i ∈ thirdReps σ, S.phase W i) = (Real.sqrt 5 : ℂ) ∧
    (∑ i ∈ thirdReps σ, S.phase W i ^ 2) = 1 := by
  have tot := third_sum σ ho a d.fixed_set
  have hc := tot (fun _ => 1) (fun _ => rfl)
  norm_num [Label] at hc
  have ht : ((thirdReps σ).card : ℂ) = 5 := by linear_combination -hc / 3
  have ha : σ a = a := (Finset.mem_filter.mp (show a ∈ fixed σ by simp [d.fixed_set])).2
  have hna : a ∉ thirdReps σ := by simp [thirdReps,ha]
  refine ⟨by exact_mod_cast ht, hna, fun i hi => d.unit_phase i (fun h => hna (h ▸ hi)), ?_⟩
  have f : S.phase W a = (Real.sqrt 5 : ℂ) := by rw [phase,d.on_fixed,S.tr_P,mul_one]
  have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0)
  have h := tot (S.phase W) d.invariant
  have g := tot (fun i => S.phase W i ^ 2) (fun i => by dsimp only; rw [d.invariant])
  dsimp only at g
  rw [d.phase_sums.1, f] at h
  rw [d.phase_sums.2, f, hq] at g
  constructor
  · linear_combination -h / 3
  · linear_combination -g / 3

theorem ThirdData.factor (d : S.ThirdData W σ a) (ho : orderOf σ = 3) (X : ℂ) :
    (∏ i ∈ thirdReps σ, (X - S.phase W i)) =
      thirdPoly (Real.sqrt 5) (∏ i ∈ thirdReps σ, S.phase W i) X := by
  obtain ⟨ht,_,hu,hs,h2⟩ := d.five ho
  exact five_factorization _ _ _ ht
    (by exact_mod_cast Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0))
    (by simp) hu hs h2 X

end SIC
end Sic4
