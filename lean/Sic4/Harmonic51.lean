import Sic4.HarmonicBase

/-! Complex spherical harmonic of bidegree (5,1). The functional below
subtracts the 5 possible one-slot contractions. -/

noncomputable section
namespace Sic4.SIC
open Harmonic Finset

private def test51 : Measure :=
  (7:ℂ) • (∑ r : Label, point (r,r,r,r,r,r)) - (1/5:ℂ) •
    (∑ r : Label, ∑ u : Label, (point (u,r,r,r,r,u) +
      point (r,u,r,r,r,u) +
      point (r,r,u,r,r,u) +
      point (r,r,r,u,r,u) +
      point (r,r,r,r,u,u)))

private theorem test51_apply (f : Six → ℂ) :
    test51 f = 7 * (∑ r, f (r,r,r,r,r,r)) - (1/5) *
      (∑ r, ∑ u, (f (u,r,r,r,r,u) +
        f (r,u,r,r,r,u) +
        f (r,r,u,r,r,u) +
        f (r,r,r,u,r,u) +
        f (r,r,r,r,u,u))) := by
  simp only [test51, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.add_apply, point_apply, smul_eq_mul]

private theorem test51_star (f : Six → ℂ) :
    test51 (fun s => star (f s)) = star (test51 f) := by
  simp only [test51_apply, Complex.star_def, map_sub, map_mul, map_sum, map_add,
    map_div₀, map_ofNat, map_one]

variable (S : SIC) (a : Label)

private def low51 (i j k l : Label) : ℂ :=
  ∑ x, S.Z a i x * S.Z a j x * S.Z a k x * S.Z a l x

private def residual51 (i j k l m n : Label) : ℂ :=
  7 * (∑ x, S.Z a i x * S.Z a j x * S.Z a k x * S.Z a l x * S.Z a m x * S.Z a x n) -
    (S.Z a i n * S.low51 a j k l m +
      S.Z a j n * S.low51 a i k l m +
      S.Z a k n * S.low51 a i j l m +
      S.Z a l n * S.low51 a i j k m +
      S.Z a m n * S.low51 a i j k l)

set_option maxHeartbeats 1200000 in
private theorem test51_kernel (i j k l m n : Label) :
    test51 (kernel (S.Z a) (S.Z a) (i,j,k,l,m,n)) =
      S.residual51 a i j k l m n := by
  rw [test51_apply]
  have term (x y : Label) :
      kernel (S.Z a) (S.Z a) (i,j,k,l,m,n) (y,x,x,x,x,y) +
      kernel (S.Z a) (S.Z a) (i,j,k,l,m,n) (x,y,x,x,x,y) +
      kernel (S.Z a) (S.Z a) (i,j,k,l,m,n) (x,x,y,x,x,y) +
      kernel (S.Z a) (S.Z a) (i,j,k,l,m,n) (x,x,x,y,x,y) +
      kernel (S.Z a) (S.Z a) (i,j,k,l,m,n) (x,x,x,x,y,y) =
      (S.Z a i y * S.Z a y n) * (S.Z a j x * S.Z a k x * S.Z a l x * S.Z a m x) +
      (S.Z a j y * S.Z a y n) * (S.Z a i x * S.Z a k x * S.Z a l x * S.Z a m x) +
      (S.Z a k y * S.Z a y n) * (S.Z a i x * S.Z a j x * S.Z a l x * S.Z a m x) +
      (S.Z a l y * S.Z a y n) * (S.Z a i x * S.Z a j x * S.Z a k x * S.Z a m x) +
      (S.Z a m y * S.Z a y n) * (S.Z a i x * S.Z a j x * S.Z a k x * S.Z a l x) := by
    unfold kernel
    ring
  simp only [term, sum_add_distrib, ← sum_mul, S.Z_contract, ← mul_sum]
  unfold kernel residual51 low51
  ring

private theorem residual51_trace (r : Label) : (∑ i, S.residual51 a i r r r r i) = 0 := by
  have t (i x : Label) :
      S.Z a i x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a x i =
        S.Z a x i * S.Z a i x * (S.Z a r x * S.Z a r x * S.Z a r x * S.Z a r x) := by
    ring
  have main : (∑ i, ∑ x, S.Z a i x * S.Z a r x * S.Z a r x * S.Z a r x *
      S.Z a r x * S.Z a x i) = 5 * S.low51 a r r r r := by
    rw [sum_comm]
    unfold low51
    simp only [t, ← sum_mul, S.Z_contract]
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by
      by_cases h : x = a
      · simp [h, S.Z_last]
      rw [S.Z_diag, if_neg h]
      ring
  have inner : (∑ i, S.Z a r i * S.low51 a i r r r) = 5 * S.low51 a r r r r := by
    unfold low51
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [← mul_assoc, ← sum_mul, S.Z_contract]
  unfold residual51
  rw [sum_sub_distrib, ← mul_sum, main]
  simp only [sum_add_distrib, ← sum_mul, S.Z_trace_sum, inner]
  ring

set_option maxHeartbeats 600000 in
private theorem residual51_all (r i : Label) :
    S.residual51 a r i r r r i = S.residual51 a i r r r r i ∧
    S.residual51 a r r i r r i = S.residual51 a i r r r r i ∧
    S.residual51 a r r r i r i = S.residual51 a i r r r r i ∧
    S.residual51 a r r r r i i = S.residual51 a i r r r r i := by
  have hl1 : S.low51 a r i r r = S.low51 a i r r r := by
    unfold low51
    apply sum_congr rfl
    intro x _
    ring
  have hl2 : S.low51 a r r i r = S.low51 a i r r r := by
    unfold low51
    apply sum_congr rfl
    intro x _
    ring
  have hl3 : S.low51 a r r r i = S.low51 a i r r r := by
    unfold low51
    apply sum_congr rfl
    intro x _
    ring
  have hm1 : (∑ x, S.Z a r x * S.Z a i x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a x i) =
      ∑ x, S.Z a i x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a x i := by
    apply sum_congr rfl
    intro x _
    ring
  have hm2 : (∑ x, S.Z a r x * S.Z a r x * S.Z a i x * S.Z a r x * S.Z a r x * S.Z a x i) =
      ∑ x, S.Z a i x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a x i := by
    apply sum_congr rfl
    intro x _
    ring
  have hm3 : (∑ x, S.Z a r x * S.Z a r x * S.Z a r x * S.Z a i x * S.Z a r x * S.Z a x i) =
      ∑ x, S.Z a i x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a x i := by
    apply sum_congr rfl
    intro x _
    ring
  have hm4 : (∑ x, S.Z a r x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a i x * S.Z a x i) =
      ∑ x, S.Z a i x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a r x * S.Z a x i := by
    apply sum_congr rfl
    intro x _
    ring
  simp only [residual51, hl1, hl2, hl3, hm1, hm2, hm3, hm4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private theorem residual51_diag (r : Label) :
    S.residual51 a r r r r r r =
      2 * (∑ x, ((7/2:ℂ)*S.Z a r x^5*(star (S.Z a r x))^1 - (5/2)*S.Z a r x^4*(star (S.Z a r x))^0)) := by
  unfold residual51 low51
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases e : r = a
  · simp [e, S.Z_first]
  rw [S.Z_diag, if_neg e, S.Z_star]
  ring

set_option maxHeartbeats 800000 in
private theorem test51_energy :
    test51 (fun r => test51 (kernel (S.Z a) (S.Z a) r)) =
      14 * (∑ i, ∑ j, ((7/2:ℂ)*S.Z a i j^5*(star (S.Z a i j))^1 - (5/2)*S.Z a i j^4*(star (S.Z a i j))^0)) := by
  rw [test51_apply]
  have htrace (r : Label) :
      (∑ u, (S.residual51 a u r r r r u +
        S.residual51 a r u r r r u +
        S.residual51 a r r u r r u +
        S.residual51 a r r r u r u +
        S.residual51 a r r r r u u)) = 0 := by
    simp only [fun i => (S.residual51_all a r i).1, fun i => (S.residual51_all a r i).2.1,
      fun i => (S.residual51_all a r i).2.2.1, fun i => (S.residual51_all a r i).2.2.2,
      sum_add_distrib, S.residual51_trace, add_zero]
  simp only [S.test51_kernel, htrace, sum_const_zero, mul_zero, sub_zero, S.residual51_diag, ← mul_sum]
  ring

theorem harmonic51_nonneg :
    0 ≤ (∑ i, ∑ j, ((7/2:ℂ)*S.Z a i j^5*(star (S.Z a i j))^1 - (5/2)*S.Z a i j^4*(star (S.Z a i j))^0)).re := by
  have hp := Harmonic.positive (kernel (S.Z a) (S.Z a))
    (reproduce _ _ (S.Z_star a) (S.Z_star a) (S.Z_contract a) (S.Z_contract a)) test51 test51_star
  rw [S.test51_energy, Complex.mul_re] at hp
  simpa using hp

end Sic4.SIC

