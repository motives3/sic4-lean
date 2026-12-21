import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A cleared adjugate for the three-label pivot in a seven-point obstruction. -/
namespace Sic4.Dyadic
open Matrix

variable {R F K : Type} [CommRing R] [Field F] [CharP F 2] [Field K]

/-- Clearing by the two successive scales gives an integral inverse with
one surviving residue entry and a middle entry divisible by four. -/
theorem seven_pivot (φ : R →+* F) (f : R →+* K)
    (units : ∀ x, φ x ≠ 0 → IsUnit x) (H : Matrix (Fin 3) (Fin 3) K)
    (diag : ∀ i, H i i = 4) (α β γ δ : R)
    (nz : f α ≠ 0 ∧ f β ≠ 0 ∧ f γ ≠ 0)
    (van : φ α = 0 ∧ φ β = 0 ∧ φ γ = 0)
    (link : α * β = δ * γ) (deep : (4 : R) ∣ δ)
    (xy : ∃ x y z : R, f x = f α * H 0 1 ∧ f y = f β * H 1 2 ∧
      f z = f γ * H 0 2 ∧ φ x ≠ 0 ∧ φ y ≠ 0)
    (lo : ∃ h k l : R, f h = H 1 0 ∧ f k = H 2 0 ∧ f l = H 2 1 ∧ φ k = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) R, H * P.map f = 1 ∧
      (∀ i j : Fin 3, φ (P i j) = if i = 0 ∧ j = 2 then 1 else 0) ∧ (4 : R) ∣ P 1 1 := by
  obtain ⟨x, y, z, fx, fy, fz, nx, ny⟩ := xy
  obtain ⟨h, k, l, fh, fk, fl, rk⟩ := lo
  let w := δ * z
  have fw : f w = f α * f β * H 0 2 := by
    change f (δ * z) = _
    have scale : f δ = f α * f β / f γ := by
      apply (eq_div_iff nz.2.2).mpr
      rw [← map_mul, ← map_mul, link]
    rw [map_mul, fz, ← mul_assoc, scale, div_mul_cancel₀ _ nz.2.2]
  have four : φ (4 : R) = 0 := by
    rw [show (4 : R) = 2 * 2 by ring, map_mul, map_ofNat, CharTwo.two_eq_zero, zero_mul]
  have dw : (4 : R) ∣ w := dvd_mul_of_dvd_left deep z
  have rw0 : φ w = 0 := by
    obtain ⟨t, ht⟩ := dw
    rw [ht, map_mul, four, zero_mul]
  let d := 64 * α * β + x * y * k + w * h * l - 4 * (β * x * h + w * k + α * y * l)
  have rd : φ d = φ x * φ y := by
    simp [d, van.1, van.2.1, rw0, rk, four]
  have fd : f d = (f α * f β) * H.det := by
    simp [d, Matrix.det_fin_three, map_ofNat, diag, fx, fy, fw, fh, fk, fl]
    ring
  let Z : Matrix (Fin 3) (Fin 3) R :=
    !![16*α*β - α*y*l, w*l - 4*β*x, x*y - 4*w;
       α*y*k - 4*α*β*h, 16*α*β - w*k, w*h - 4*α*y;
       α*β*(h*l - 4*k), β*x*k - 4*α*β*l, 16*α*β - β*x*h]
  have fZ : Z.map f = (f α * f β) • H.adjugate := by
    rw [Matrix.adjugate_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, map_ofNat, diag, fx, fy, fw, fh, fk, fl] <;> ring
  have rZ (i j : Fin 3) :
      φ (Z i j) = if i = 0 ∧ j = 2 then φ d else 0 := by
    fin_cases i <;> fin_cases j <;> simp [Z, van.1, van.2.1, rw0, rd, four]
  have ud : IsUnit d := units d (by rw [rd]; exact mul_ne_zero nx ny)
  obtain ⟨a, ha⟩ := ud.exists_left_inv
  refine ⟨a • Z, ?_, ?_, ?_⟩
  · have scale : (a • Z).map f = f a • Z.map f := by
      ext i j
      simp
    rw [scale, fZ, mul_smul_comm, mul_smul_comm, Matrix.mul_adjugate,
      smul_smul, smul_smul, mul_assoc (f a), ← fd, ← map_mul, ha, map_one, one_smul]
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, rZ]
    split
    · rw [← map_mul, ha, map_one]
    · rw [mul_zero]
  · rw [Matrix.smul_apply, smul_eq_mul]
    apply dvd_mul_of_dvd_right
    change (4 : R) ∣ 16 * α * β - w * k
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (show (4 : R) ∣ 16 from ⟨4, by ring⟩) _) _) (dvd_mul_of_dvd_left dw _)

end Sic4.Dyadic
