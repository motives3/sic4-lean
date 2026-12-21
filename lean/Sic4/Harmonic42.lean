import Sic4.Harmonic42Trace

/-! Complex spherical harmonic of bidegree (4,2). The functional below
subtracts the 8 possible one-slot contractions. -/

noncomputable section
namespace Sic4.SIC
open Harmonic Finset

private def test42 : Measure :=
  (7:ℂ) • (∑ r : Label, point (r,r,r,r,r,r)) - (1/5:ℂ) •
    (∑ r : Label, ∑ u : Label, (point (u,r,r,r,u,r) +
      point (r,u,r,r,u,r) +
      point (r,r,u,r,u,r) +
      point (r,r,r,u,u,r) +
      point (u,r,r,r,r,u) +
      point (r,u,r,r,r,u) +
      point (r,r,u,r,r,u) +
      point (r,r,r,u,r,u)))

private theorem test42_apply (f : Six → ℂ) :
    test42 f = 7 * (∑ r, f (r,r,r,r,r,r)) - (1/5) *
      (∑ r, ∑ u, (f (u,r,r,r,u,r) +
        f (r,u,r,r,u,r) +
        f (r,r,u,r,u,r) +
        f (r,r,r,u,u,r) +
        f (u,r,r,r,r,u) +
        f (r,u,r,r,r,u) +
        f (r,r,u,r,r,u) +
        f (r,r,r,u,r,u))) := by
  simp only [test42, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.add_apply, point_apply, smul_eq_mul]

private theorem test42_star (f : Six → ℂ) :
    test42 (fun s => star (f s)) = star (test42 f) := by
  simp only [test42_apply, Complex.star_def, map_sub, map_mul, map_sum, map_add,
    map_div₀, map_ofNat, map_one]

variable (S : SIC) (a : Label)

set_option maxHeartbeats 1200000 in
private theorem test42_kernel (i j k l m n : Label) :
    test42 (kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n)) =
      S.residual42 a i j k l m n := by
  rw [test42_apply]
  have term (x y : Label) :
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (y,x,x,x,y,x) +
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (x,y,x,x,y,x) +
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (x,x,y,x,y,x) +
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (x,x,x,y,y,x) +
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (y,x,x,x,x,y) +
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (x,y,x,x,x,y) +
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (x,x,y,x,x,y) +
      kernel (S.Z a) (fun u v => S.Z a v u) (i,j,k,l,m,n) (x,x,x,y,x,y) =
      (S.Z a i y * S.Z a y m) * (S.Z a j x * S.Z a k x * S.Z a l x * S.Z a x n) +
      (S.Z a j y * S.Z a y m) * (S.Z a i x * S.Z a k x * S.Z a l x * S.Z a x n) +
      (S.Z a k y * S.Z a y m) * (S.Z a i x * S.Z a j x * S.Z a l x * S.Z a x n) +
      (S.Z a l y * S.Z a y m) * (S.Z a i x * S.Z a j x * S.Z a k x * S.Z a x n) +
      (S.Z a i y * S.Z a y n) * (S.Z a j x * S.Z a k x * S.Z a l x * S.Z a x m) +
      (S.Z a j y * S.Z a y n) * (S.Z a i x * S.Z a k x * S.Z a l x * S.Z a x m) +
      (S.Z a k y * S.Z a y n) * (S.Z a i x * S.Z a j x * S.Z a l x * S.Z a x m) +
      (S.Z a l y * S.Z a y n) * (S.Z a i x * S.Z a j x * S.Z a k x * S.Z a x m) := by
    unfold kernel
    ring
  simp only [term, sum_add_distrib, ← sum_mul, S.Z_contract, ← mul_sum]
  unfold kernel residual42 low42
  ring

private theorem residual42_diag (r : Label) :
    S.residual42 a r r r r r r =
      (∑ x, ((7:ℂ)*S.Z a r x^4*(star (S.Z a r x))^2 - 8*S.Z a r x^3*(star (S.Z a r x))^1 + 2*S.Z a r x^2*(star (S.Z a r x))^0)) := by
  have h2 := S.Z_sum_sq a r
  simp only [pow_zero,mul_one,sum_add_distrib,← mul_sum, h2, mul_zero, add_zero]
  unfold residual42 low42
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases e : r = a
  · simp [e, S.Z_first]
  rw [S.Z_diag, if_neg e, S.Z_star]
  ring

set_option maxHeartbeats 800000 in
private theorem test42_energy :
    test42 (fun r => test42 (kernel (S.Z a) (fun u v => S.Z a v u) r)) =
      7 * (∑ i, ∑ j, ((7:ℂ)*S.Z a i j^4*(star (S.Z a i j))^2 - 8*S.Z a i j^3*(star (S.Z a i j))^1 + 2*S.Z a i j^2*(star (S.Z a i j))^0)) := by
  rw [test42_apply]
  have htrace (r : Label) :
      (∑ u, (S.residual42 a u r r r u r +
        S.residual42 a r u r r u r +
        S.residual42 a r r u r u r +
        S.residual42 a r r r u u r +
        S.residual42 a u r r r r u +
        S.residual42 a r u r r r u +
        S.residual42 a r r u r r u +
        S.residual42 a r r r u r u)) = 0 := by
    simp only [fun i j k l n => S.residual42_swap56 a i j k l r n,
      fun u => S.residual42_swap12 a r u r r u r, fun u => S.residual42_swap13 a r r u r u r,
      fun u => S.residual42_swap14 a r r r u u r, sum_add_distrib,
      S.residual42_trace, add_zero]
  simp only [S.test42_kernel, htrace, sum_const_zero, mul_zero, sub_zero, S.residual42_diag]

theorem harmonic42_nonneg :
    0 ≤ (∑ i, ∑ j, ((7:ℂ)*S.Z a i j^4*(star (S.Z a i j))^2 - 8*S.Z a i j^3*(star (S.Z a i j))^1 + 2*S.Z a i j^2*(star (S.Z a i j))^0)).re := by
  have sy (i j : Label) : star (S.Z a j i) = S.Z a i j := S.Z_star a j i
  have cy (i j : Label) : (∑ k, S.Z a k i * S.Z a j k) = 5 * S.Z a j i := by
    simp_rw [mul_comm (S.Z a _ i)]
    exact S.Z_contract a j i
  have hp := Harmonic.positive (kernel (S.Z a) (fun u v => S.Z a v u))
    (reproduce _ _ (S.Z_star a) sy (S.Z_contract a) cy) test42 test42_star
  rw [S.test42_energy, Complex.mul_re] at hp
  simpa using hp

end Sic4.SIC

