import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar constraints for the five tails of a three-point Fourier block.
The field need not be ordered. The only order argument is over the integers. -/

noncomputable section
namespace Sic4.FourierScalars

variable {K : Type*} [Field K]

def c (k : K) (a : ℕ) : K := 4 + 5*k - a
def d (k : K) (b : ℕ) : K := 9 - 5*k - b
def S (e k : K) (a b : ℕ) : K := c k a + d k b * e
def U (e k : K) (a b : ℕ) : K := c k a + d k b * e^2

variable {k e : K} {a b : ℕ}

theorem c_add_d (k : K) (hab : a+b = 8) : c k a + d k b = 5 := by
  have hc : (a : K) + b = 8 := by rw [← Nat.cast_add, hab]; norm_num
  unfold c d
  linear_combination -hc

theorem cube_eq_one (he : e^2 + e + 1 = 0) : e^3 = 1 := by
  linear_combination (e-1)*he

def alpha (e k : K) : K := k + (1-k)*e
def beta (e k : K) : K := k + (1-k)*e^2

private theorem fourth_eq (he : e^2 + e + 1 = 0) : e^4 = e := by
  linear_combination e*cube_eq_one he

/-- The diagonal, cyclic and reverse coefficients of the rank-two block
give the two scalar identities used to subtract its internal moments. -/
theorem core_moments (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4) :
    5*alpha e k*beta e k = 1 ∧ 5*((alpha e k)^3+(beta e k)^3) = -2 := by
  have hp : 5*alpha e k*beta e k = 1 := by
    unfold alpha beta
    linear_combination -hk + 5*k*(1-k)*he + 5*(1-k)^2*cube_eq_one he
  have hs : alpha e k + beta e k = 3*k-1 := by
    unfold alpha beta
    linear_combination (1-k)*he
  have hq : 5*(alpha e k+beta e k)^2 - 5*(alpha e k+beta e k) + 2 = 0 := by
    rw [hs]
    linear_combination -3*hk
  refine ⟨hp, ?_⟩
  linear_combination (alpha e k+beta e k+1)*hq - 3*(alpha e k+beta e k)*hp

theorem first_forward (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4) (a b : ℕ) :
    5*(2*alpha e k - (beta e k)^2) - a - b*e = S e k a b := by
  unfold S c d alpha beta
  linear_combination (1+e)*hk - 10*k*(1-k)*he - 5*(1-k)^2*fourth_eq he

theorem first_backward (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4) (a b : ℕ) :
    5*(2*beta e k - (alpha e k)^2) - a - b*e^2 = U e k a b := by
  have h : (e^2)^2 + e^2 + 1 = 0 := by linear_combination fourth_eq he + he
  have hb : beta (e^2) k = alpha e k := by
    unfold beta alpha
    linear_combination (1-k)*fourth_eq he
  have h' := first_forward h hk a b
  rw [hb] at h'
  exact h'

/-- The second power sums exchange the two first power sums. -/
theorem second_forward (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4) (a b : ℕ) :
    -10*(alpha e k)^2 - 25*(beta e k)^4 - a - b*e^2 = U e k a b := by
  obtain ⟨hp,hq⟩ := core_moments he hk
  linear_combination first_backward he hk a b - 5*beta e k*hq + 5*(alpha e k)^2*hp

theorem second_backward (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4) (a b : ℕ) :
    -10*(beta e k)^2 - 25*(alpha e k)^4 - a - b*e = S e k a b := by
  obtain ⟨hp,hq⟩ := core_moments he hk
  linear_combination first_forward he hk a b - 5*alpha e k*hq + 5*(beta e k)^2*hp

/-- The common-numerator or common-denominator mixed sum after removing
the three central entries and the two known profiles. -/
theorem mixed_residue (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4) (hab : a+b = 8) :
    40*alpha e k*beta e k -
      25*(alpha e k*beta e k + (alpha e k)^3 + (beta e k)^3) - a - b = 5 := by
  obtain ⟨hp,hq⟩ := core_moments he hk
  have hc : (a : K) + b = 8 := by rw [← Nat.cast_add, hab]; norm_num
  linear_combination 3*hp - 5*hq - hc

private theorem w_sq (hk : 15*k*(1-k) = 4) : (30*k-15)^2 + 15 = 0 := by
  linear_combination -60*hk

variable [CharZero K]

private theorem w_ne_int (hk : 15*k*(1-k) = 4) (m : ℤ) :
    30*k - 15 ≠ (m : K) := by
  intro h
  have hsq := w_sq hk
  rw [h] at hsq
  have hbad : m^2 + 15 = 0 := by exact_mod_cast hsq
  nlinarith [sq_nonneg m]

theorem c_ne_nat (hk : 15*k*(1-k) = 4) (a n : ℕ) : c k a ≠ (n : K) := by
  intro h
  unfold c at h
  apply w_ne_int hk (6*(n:ℤ) + 6*a - 39)
  push_cast
  linear_combination 6*h

theorem d_ne_nat (hk : 15*k*(1-k) = 4) (b n : ℕ) : d k b ≠ (n : K) := by
  intro h
  unfold d at h
  apply w_ne_int hk (39 - 6*(n:ℤ) - 6*b)
  push_cast
  linear_combination -6*h

private theorem affine_ne_zero {w : K} (hw : w^2 + 15 = 0)
    (m n : ℤ) (hm : 0 < m) : (m : K) + (n : K)*w ≠ 0 := by
  intro h
  have hnorm : (m : K)^2 + 15*(n : K)^2 = 0 := by
    linear_combination ((m : K) - (n : K)*w)*h + (n : K)^2*hw
  have hbad : m^2 + 15*n^2 = 0 := by exact_mod_cast hnorm
  nlinarith [sq_nonneg n, sq_pos_of_pos hm]

/-- An integral norm argument for all multiplicities at once. -/
private theorem norm_obstruction {w : K} (hw : w^2 + 15 = 0) (n : ℤ) :
    (3*(n : K)^2 - 2 + (n : K)*w)^2 + 76 ≠ 0 := by
  intro h
  have hpos : 0 < 9*n^4 - 27*n^2 + 80 := by
    nlinarith [sq_nonneg (6*n^2-9)]
  apply affine_ne_zero hw _ (6*n^3 - 4*n) hpos
  push_cast
  linear_combination h - (n : K)^2*hw

omit [CharZero K] in
private theorem moment_identities (he : e^2 + e + 1 = 0) {x y : K} (h : x+y = 5) :
    (x+y*e)*(x+y*e^2) = 25 - 3*x*y ∧
    (x+y*e)^3 + (x+y*e^2)^3 = 15*((x+y*e)*(x+y*e^2)) - 125 := by
  have hu : (x+y*e)*(x+y*e^2) = 25 - 3*x*y := by
    linear_combination x*y*he + y^2*cube_eq_one he + (x+y+5)*h
  refine ⟨hu, ?_⟩
  have hs : (x+y*e)+(x+y*e^2) = 2*x-y := by linear_combination y*he
  rw [show (x+y*e)^3 + (x+y*e^2)^3 =
    ((x+y*e)+(x+y*e^2))^3 - 3*((x+y*e)*(x+y*e^2))*((x+y*e)+(x+y*e^2)) by ring, hs, hu]
  rw [show y = 5-x from by linear_combination h]
  ring

omit [CharZero K] in
/-- The discrepancy only uses the two profile coefficients and their sum. -/
theorem mixed_discrepancy (he : e^2 + e + 1 = 0) {x y : K} (h : x+y = 5) :
    (10-(x+y*e)*(x+y*e^2))^2 -
      (2*(x+y*e^2)-(x+y*e)^2)*(2*(x+y*e)-(x+y*e^2)^2) = -18*x*y := by
  obtain ⟨hb,ht⟩ := moment_identities he h
  linear_combination 2*ht + 6*hb

theorem mixed_obstruction (he : e^2 + e + 1 = 0) {x y : K} (h : x+y = 5)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (10-(x+y*e)*(x+y*e^2))^2 ≠
      (2*(x+y*e^2)-(x+y*e)^2)*(2*(x+y*e)-(x+y*e^2)^2) := by
  apply sub_ne_zero.mp
  rw [mixed_discrepancy he h]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hx) hy

omit [CharZero K] in
/-- Two ordered pairs with the required sums, square sums and mixed sum
would make the discrepancy zero. -/
theorem two_tail_identity {s u x₁ x₂ y₁ y₂ : K}
    (hs : x₁+x₂ = s) (hu : y₁+y₂ = u)
    (hsq : x₁^2+x₂^2 = u) (huq : y₁^2+y₂^2 = s) (hm : x₁*y₁+x₂*y₂ = 5) :
    (10-s*u)^2 = (2*u-s^2)*(2*s-u^2) := by
  have hx : (x₁-x₂)^2 = 2*u-s^2 := by linear_combination 2*hsq - (x₁+x₂+s)*hs
  have hy : (y₁-y₂)^2 = 2*s-u^2 := by linear_combination 2*huq - (y₁+y₂+u)*hu
  have hp : (x₁-x₂)*(y₁-y₂) = 10-s*u := by
    linear_combination 2*hm - (x₁+x₂)*hu - u*hs
  rw [← hp, mul_pow, hx, hy]

theorem no_two_tails (he : e^2 + e + 1 = 0) {x y : K} (h : x+y = 5)
    (hx : x ≠ 0) (hy : y ≠ 0) {x₁ x₂ y₁ y₂ : K}
    (hs : x₁+x₂ = x+y*e) (hu : y₁+y₂ = x+y*e^2)
    (hsq : x₁^2+x₂^2 = x+y*e^2) (huq : y₁^2+y₂^2 = x+y*e)
    (hm : x₁*y₁+x₂*y₂ = 5) : False :=
  mixed_obstruction he h hx hy (two_tail_identity hs hu hsq huq hm)

private theorem prod_obstruction (hk : 15*k*(1-k) = 4) (hab : a+b = 8) :
    (25 - 3*c k a*d k b - 7)^2 + 76 ≠ 0 := by
  have hsum := c_add_d k hab
  have hd : d k b = 5 - c k a := by linear_combination hsum
  rw [hd]
  unfold c
  have hB : 25 - 3*(4+5*k-a)*(5-(4+5*k-a)) - 7 =
      3*(4-(a : K))^2 - 2 + (4-(a : K))*(30*k-15) := by
    linear_combination -5*hk
  rw [hB]
  simpa only [Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] using
    norm_obstruction (w_sq hk) (4-(a : ℤ))

omit [CharZero K] in
private theorem elementary_nonzero {s u : K} (ht : s^3+u^3 = 15*(s*u)-125)
    (hn : (s*u-7)^2+76 ≠ 0) : s^2 ≠ u ∧ u^2 ≠ s := by
  have hprod : (s^2-u)*(u^2-s) = (s*u-7)^2 + 76 := by
    linear_combination -ht
  rw [← hprod] at hn
  constructor
  · intro h
    apply hn
    rw [h, sub_self, zero_mul]
  · intro h
    apply hn
    rw [h, sub_self, mul_zero]

/-- Neither second elementary moment vanishes, and the two-tail
mixed-moment equation fails for every allocation of the eight profiles. -/
theorem scalar_obstruction (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4)
    (hab : a+b = 8) :
    S e k a b ^ 2 ≠ U e k a b ∧ U e k a b ^ 2 ≠ S e k a b ∧
    (10-S e k a b * U e k a b)^2 ≠
      (2*U e k a b - S e k a b ^ 2)*(2*S e k a b - U e k a b ^ 2) := by
  have hsum := c_add_d k hab
  obtain ⟨hb,ht⟩ := moment_identities he hsum
  obtain ⟨hu,hs⟩ := elementary_nonzero ht (by rw [hb]; exact prod_obstruction hk hab)
  exact ⟨hu,hs,mixed_obstruction he hsum (by simpa using c_ne_nat hk a 0)
    (by simpa using d_ne_nat hk b 0)⟩

/-- Equivalent input with the two elementary products instead of the square sums. -/
theorem no_two_tail_products (he : e^2 + e + 1 = 0) (hk : 15*k*(1-k) = 4)
    (hab : a+b = 8) {x₁ x₂ y₁ y₂ : K}
    (hs : x₁+x₂ = S e k a b) (hu : y₁+y₂ = U e k a b)
    (hp : x₁*x₂ = ((S e k a b)^2 - U e k a b)/2)
    (hq : y₁*y₂ = ((U e k a b)^2 - S e k a b)/2)
    (hm : x₁*y₁+x₂*y₂ = 5) : False := by
  apply (scalar_obstruction he hk hab).2.2
  apply two_tail_identity hs hu _ _ hm
  · linear_combination (x₁+x₂+S e k a b)*hs - 2*hp
  · linear_combination (y₁+y₂+U e k a b)*hu - 2*hq

end Sic4.FourierScalars
