import Sic4.SignRows
import Sic4.ShapeFiniteness
import Mathlib.Tactic.Module

/-! Energy bound for a sign change between two rank-four Gram matrices. -/

namespace Sic4.SIC
open Matrix Finset
open scoped Classical Matrix ComplexOrder

/-- Orthogonal projection onto the column space, including the zero-rank case. -/
private theorem column_projector (D : Matrix Label Label ℂ) :
    ∃ P : Matrix Label Label ℂ, Pᴴ = P ∧ P * P = P ∧ P * D = D ∧ P.trace = D.rank := by
  let R := LinearMap.range D.mulVecLin
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank ℂ R = Module.finrank ℂ (Fin D.rank → ℂ) by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; rfl)
  let A := (R.subtype.comp e.symm.toLinearMap).toMatrix'
  let B := (e.toLinearMap.comp D.mulVecLin.rangeRestrict).toMatrix'
  have fac : A * B = D := by
    apply Matrix.toLin'.injective
    unfold A B
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change (e.symm (e (D.mulVecLin.rangeRestrict x))).val = D.mulVecLin x
    rw [e.symm_apply_apply]
    rfl
  have inj : Function.Injective A.mulVecLin := by
    unfold A
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    exact Subtype.val_injective.comp e.symm.injective
  have unit : IsUnit (Aᴴ * A).det := by
    apply (isUnit_iff_isUnit_det _).mp
    apply mulVec_injective_iff_isUnit.mp
    change Function.Injective (Aᴴ * A).mulVecLin
    rw [← LinearMap.ker_eq_bot, ker_mulVecLin_conjTranspose_mul_self]
    exact LinearMap.ker_eq_bot.mpr inj
  let P := A * (Aᴴ * A)⁻¹ * Aᴴ
  have left : P * A = A := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ unit, Matrix.mul_one]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · unfold P
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  · change P * (A * (Aᴴ * A)⁻¹ * Aᴴ) = P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, left]
  · rw [← fac, ← Matrix.mul_assoc, left]
  · unfold P
    rw [trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ unit,
      trace_one, Fintype.card_fin]

private theorem square_rank_bound (D E : Matrix Label Label ℂ)
    (eh : Eᴴ = E) (sq : E * E = (16 : ℂ) • (1 : Matrix Label Label ℂ) - D * D) :
    (D * D).trace.re ≤ 16 * D.rank := by
  obtain ⟨P, ph, pp, pd, pt⟩ := column_projector D
  have nonneg (X : Matrix Label Label ℂ) : 0 ≤ (Xᴴ * X).trace.re := by
    have h : (Xᴴ * X).trace.re = ∑ i, ∑ j, Complex.normSq (X j i) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.coe_reAddGroupHom, map_sum]
      simp only [Complex.coe_reAddGroupHom, Complex.ofReal_re]
    rw [h]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have nn := nonneg (E * P)
  rw [conjTranspose_mul, ph, eh, ← Matrix.mul_assoc, trace_mul_comm _ P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp, Matrix.mul_assoc, sq,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, pd,
    trace_sub, trace_smul, pt, smul_eq_mul] at nn
  apply sub_nonneg.mp
  simpa using nn

private theorem reciprocal_square (M : Matrix Label Label ℂ) (r : M.rank ≤ 4)
    (diag : ∀ i, M i i = 1) (pair : ∀ i j, i ≠ j → M i j * M j i = 1/5) :
    M * M = (4 : ℂ) • M := by
  obtain ⟨R, h⟩ := Reciprocal.of_gram_rank_le M r diag pair (by norm_num)
  rw [← h]
  ext i j
  exact R.gram_square R.forced_angle i j

set_option maxHeartbeats 650000 in
/-- Each changed ordered pair contributes 4/5 to the squared difference.
Compressing the identity for the two scaled projections to the range of
the difference bounds the total by sixteen times its rank. -/
theorem flip_energy (S : SIC) (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (sg : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j)
    (rk : (S.signGram - T).rank ≤ 4) :
    ∑ i, (Finset.univ.filter (fun j => (S.signGram - T) i j ≠ 0)).card ≤ 80 := by
  let G := S.signGram
  let D := G - T
  let E := (4 : ℂ) • (1 : Matrix Label Label ℂ) - G - T
  have gp (i j : Label) (h : i ≠ j) : G i j * G j i = 1/5 :=
    (S.overlap_reciprocal i j).trans (if_neg h)
  have gh (i j) : star (G j i) = G i j := by
    change star (overlap (S.v j) (S.v i)) = overlap (S.v i) (S.v j)
    rw [overlap, overlap, ← Matrix.star_dotProduct]
  have both (i j) : (T i j = G i j ∧ T j i = G j i) ∨ (T i j = -G i j ∧ T j i = -G j i) := by
    by_cases h : i = j
    · subst j
      have e : T i i = G i i := (diag i).trans (S.unit i).symm
      exact .inl ⟨e, e⟩
    have nz : T i j ≠ 0 := left_ne_zero_of_mul (by rw [pair i j h]; norm_num)
    rcases sg i j with e | e
    · left
      refine ⟨e, mul_left_cancel₀ nz ?_⟩
      rw [pair i j h, e]
      exact (gp i j h).symm
    · right
      refine ⟨e, mul_left_cancel₀ nz ?_⟩
      rw [pair i j h, e, neg_mul_neg]
      exact (gp i j h).symm
  have eh : Eᴴ = E := by
    have g : Gᴴ = G := Matrix.ext fun i j => gh i j
    have t : Tᴴ = T := by
      ext i j
      rw [conjTranspose_apply]
      rcases both i j with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b, gh]
      · rw [a, b, star_neg, gh]
    simp only [E, conjTranspose_sub, conjTranspose_ofNat_smul, conjTranspose_one, g, t]
  have sq : E * E = (16 : ℂ) • (1 : Matrix Label Label ℂ) - D * D := by
    have g := reciprocal_square G S.signGram_rank S.unit gp
    have t := reciprocal_square T rt diag pair
    simp only [E, D, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, g, t]
    module
  have bound := square_rank_bound D E eh sq
  have term (i j) : D i j * D j i = if D i j ≠ 0 then 4/5 else 0 := by
    by_cases h : D i j ≠ 0
    · have ij : i ≠ j := by
        rintro rfl
        exact h (sub_eq_zero.mpr ((S.unit i).trans (diag i).symm))
      obtain ⟨a, b⟩ := (both i j).resolve_left (fun e => h (sub_eq_zero.mpr e.1.symm))
      rw [if_pos h]
      change (G i j - T i j) * (G j i - T j i) = _
      rw [a, b]
      linear_combination 4 * gp i j ij
    · rw [if_neg h, not_ne_iff.mp h, zero_mul]
  let m := ∑ i, (univ.filter (fun j => D i j ≠ 0)).card
  have energy : (D * D).trace = (m : ℂ) * (4/5) := by
    simp only [m, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, term, ← sum_filter,
      sum_const, nsmul_eq_mul, Nat.cast_sum, sum_mul]
  have r : (D.rank : ℝ) ≤ 4 := by exact_mod_cast rk
  rw [energy] at bound
  norm_num at bound
  have c : (m : ℝ) ≤ 80 := by linarith
  exact_mod_cast c

end Sic4.SIC
