import Sic4.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A rank obstruction to sparse changes of the SIC expansion.
Only the outer-product representation of the summands is needed. -/
namespace Sic4
open Matrix
open scoped Matrix

/-- Sylvester's inequality, by restricting the first map to the image
of the second and bounding the kernel of that restriction. -/
theorem sylvester_bound {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card m := by
  let f := A.mulVecLin
  let g := B.mulVecLin
  let R := LinearMap.range g
  let r := f.domRestrict R
  let inc : LinearMap.ker r →ₗ[ℂ] LinearMap.ker f :=
    (R.subtype.comp (LinearMap.ker r).subtype).codRestrict (LinearMap.ker f)
      (fun x => x.property)
  have hi : Function.Injective inc := by
    intro x y he
    have h := congrArg (fun u : LinearMap.ker f => u.val) he
    exact Subtype.ext (Subtype.ext h)
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  have hh : Module.finrank ℂ (LinearMap.range (f.comp g)) + Module.finrank ℂ (LinearMap.ker r) =
      Module.finrank ℂ R := by
    rw [LinearMap.range_comp, ← LinearMap.range_domRestrict]
    exact r.finrank_range_add_finrank_ker
  have hv := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hv
  rw [Matrix.rank, Matrix.rank, Matrix.rank, mulVecLin_mul]
  change Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ R ≤
    Module.finrank ℂ (LinearMap.range (f.comp g)) + Fintype.card m
  omega

private theorem rank_le_adjoint {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    A.rank ≤ Aᴴ.rank := by
  have he : LinearMap.ker (Aᴴ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec]
    constructor
    · intro h
      have z : star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
        rw [star_mulVec, ← dotProduct_mulVec, h, dotProduct_zero]
      have hsum : (∑ i, Complex.normSq ((A *ᵥ x) i)) = 0 := by
        apply Complex.ofReal_injective
        rw [show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl, map_sum, map_zero]
        simpa only [dotProduct, Pi.star_apply, Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.ofRealHom_eq_coe] using z
      funext i
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hsum i
          (Finset.mem_univ _))
    · intro h
      rw [h, mulVec_zero]
  have h := (Aᴴ * A).mulVecLin.finrank_range_add_finrank_ker
  rw [he] at h
  have eq : A.rank = (Aᴴ*A).rank :=
    Nat.add_right_cancel (A.mulVecLin.finrank_range_add_finrank_ker.trans h.symm)
  exact eq.trans_le (Matrix.rank_mul_le_left _ _)

/-- A combination of rank-one outer products with nonzero coefficients
on its support has rank at least twice the span dimension minus the
size of the support. No bound on the signs or phases is assumed. -/
theorem SIC.trade_rank (S : SIC) (t : Finset Label) (c : Label → ℂ)
    (hc : ∀ i ∈ t, c i ≠ 0) (X : Mat) (hx : X = ∑ i ∈ t, c i • S.P i) :
    2 * Module.finrank ℂ (Submodule.span ℂ (S.v '' (↑t : Set Label))) ≤
      Matrix.rank X + t.card := by
  classical
  let A : Matrix (Fin 4) t ℂ := Matrix.of fun i j => S.v j.val i
  let D : Matrix t t ℂ := diagonal (fun j => c j.val)
  have col : Set.range A.col = S.v '' (↑t : Set Label) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have hd : IsUnit D.det := by
    rw [show D = diagonal (fun j : t => c j.val) from rfl, det_diagonal]
    apply IsUnit.mk0
    exact Finset.prod_ne_zero_iff.mpr fun (j : t) _ => hc j.val j.property
  have eq : A * D * Aᴴ = X := by
    rw [hx, ← Finset.sum_attach]
    ext i j
    simp only [A, D, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply, Matrix.of_apply, SIC.P, vecMulVec_apply, Pi.star_apply]
    simp [Matrix.diagonal_apply, mul_comm, mul_assoc]
  have hl := sylvester_bound (A * D) Aᴴ
  rw [eq, Matrix.rank_mul_eq_left_of_isUnit_det D A hd, Fintype.card_coe] at hl
  rw [← col, ← Matrix.rank_eq_finrank_span_cols]
  have h := rank_le_adjoint A
  omega

end Sic4
