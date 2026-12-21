import Sic4.QuartetDef
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Linarith

/-! Reconstruction in the coordinates measured by a positive quartet. -/

noncomputable section
namespace Sic4

structure Quartet (S : SIC) where
  b : Fin 4 → Label
  inj : Function.Injective b
  gram : ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) = (Real.sqrt 5 : ℂ)/5

namespace Quartet
open Matrix Finset
open scoped Matrix

def q : ℂ := Real.sqrt 5
def s : ℝ := Real.sqrt (2+2*Real.sqrt 5)
def r : ℂ := (3-q)/4

theorem qsq : q^2 = 5 := by
  unfold q
  exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
theorem qstar : star q = q := by simp [q]
theorem ssq : s^2 = 2+2*Real.sqrt 5 := by
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg 5])
theorem s_ne : s ≠ 0 := by
  intro h
  have t := ssq
  rw [h] at t
  nlinarith [Real.sqrt_nonneg 5]
theorem c_ne : (5:ℂ)-q ≠ 0 := by
  intro h
  have t := qsq
  rw [← sub_eq_zero.mp h] at t
  norm_num at t

variable {S : SIC} (Q : Quartet S)

def M : Mat := Matrix.of fun i j => q * star (S.v (Q.b i) j)
def J : Mat := Matrix.of fun _ _ => 1

theorem measure (x : Vec) (i : Fin 4) :
    (Q.M *ᵥ x) i = q * overlap (S.v (Q.b i)) x := by
  simp [M, mulVec, overlap, dotProduct, mul_assoc, Finset.mul_sum]

private theorem row_gram : Q.M * Q.Mᴴ = (5-q) • (1 : Mat) + q • J := by
  ext i j
  have h : (Q.M * Q.Mᴴ) i j = q^2 * overlap (S.v (Q.b i)) (S.v (Q.b j)) := by
    simp only [Matrix.mul_apply, M, of_apply, conjTranspose_apply, StarMul.star_mul,
      star_star, qstar, overlap, dotProduct, Pi.star_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h, qsq]
  by_cases ij : i = j
  · subst j
    simp [J, S.unit]
  · rw [Q.gram i j ij]
    simp [J, ij, q]
    ring

private theorem inv_row : Q.Mᴴ * ((1 : Mat) - r • J) * Q.M = (5-q) • (1 : Mat) := by
  have hJ : J*J = (4:ℂ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have h : Q.M * (Q.Mᴴ * ((1 : Mat) - r • J)) = (5-q) • (1 : Mat) := by
    rw [← Matrix.mul_assoc, Q.row_gram, Matrix.mul_sub, mul_one, mul_smul_comm,
      Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hJ, smul_smul,
      ← add_smul, smul_smul, show r * (5-q+q*4) = q by unfold r; linear_combination -3/4*qsq,
      add_sub_cancel_right]
  have inv : Q.M * ((5-q)⁻¹ • (Q.Mᴴ * ((1 : Mat) - r • J))) = 1 := by
    rw [mul_smul_comm, h, smul_smul, inv_mul_cancel₀ c_ne, one_smul]
  have rev := Matrix.mul_eq_one_comm.mp inv
  rw [smul_mul_assoc] at rev
  have hh := congrArg (fun A : Mat => (5-q) • A) rev
  simpa only [smul_smul, mul_inv_cancel₀ c_ne, one_smul] using hh

theorem reconstruct (x y : Vec) :
    (5-q) * overlap x y =
      overlap (Q.M *ᵥ x) (Q.M *ᵥ y) -
      r * star (∑ i, (Q.M *ᵥ x) i) * (∑ i, (Q.M *ᵥ y) i) := by
  have h (u v : Vec) : star u ⬝ᵥ J *ᵥ v = star (∑ i, u i) * ∑ i, v i := by
    simp only [J, mulVec, dotProduct, of_apply, one_mul, Pi.star_apply, star_sum, sum_mul]
  calc
    _ = star x ⬝ᵥ (Q.Mᴴ * ((1 : Mat) - r • J) * Q.M) *ᵥ y := by
      rw [Q.inv_row, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, overlap]
    _ = _ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, sub_mulVec,
        one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, h,
        overlap, mul_assoc]

def rest : Finset Label := (univ.image Q.b)ᶜ

theorem mem_rest (k : Label) : k ∈ Q.rest ↔ ∀ i, Q.b i ≠ k := by
  simp [rest]

theorem rest_card : Q.rest.card = 12 := by
  rw [rest, card_compl, card_image_of_injective _ Q.inj]
  simp [Label]

theorem unit_entry (k : Label) (hk : k ∈ Q.rest) (i : Fin 4) :
    Complex.normSq ((Q.M *ᵥ S.v k) i) = 1 := by
  rw [measure, Complex.normSq_mul, S.angle _ _ ((Q.mem_rest k).mp hk i), q,
    Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)]
  norm_num

theorem abs_sum (k : Label) (hk : k ∈ Q.rest) :
    Complex.normSq (∑ i, (Q.M *ᵥ S.v k) i) = s^2 := by
  have h := Q.reconstruct (S.v k) (S.v k)
  have f (i : Fin 4) : star ((Q.M *ᵥ S.v k) i) * (Q.M *ᵥ S.v k) i = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Q.unit_entry k hk i,
      Complex.ofReal_one]
  rw [S.unit, mul_one, mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    overlap, dotProduct] at h
  simp only [Pi.star_apply, f, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at h
  apply Complex.ofReal_injective
  rw [ssq]
  push_cast
  change _ = 2+2*q
  unfold r at h
  linear_combination (3+q)*h +
    (1+((Complex.normSq (∑ i, (Q.M *ᵥ S.v k) i) : ℂ)/4))*qsq

end Quartet
end Sic4
