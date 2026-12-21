import Sic4.ThirdQuintic

/-! The sign ambiguity in the product of the five phases. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

theorem projection_probability (S : SIC) (E : Mat) (hh : Eᴴ = E) (he : E * E = E)
    (i : Label) : 0 ≤ (E * S.P i).trace.re := by
  let A := E * S.P i
  have ht : (Aᴴ * A).trace = (E * S.P i).trace := by
    unfold A
    rw [conjTranspose_mul, hh, S.P_hermitian, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ E E, he, trace_mul_comm, ← Matrix.mul_assoc, S.P_idem,
      trace_mul_comm]
  rw [← ht, Matrix.trace, ← Complex.coe_reAddGroupHom, map_sum, Complex.coe_reAddGroupHom]
  apply Finset.sum_nonneg
  intro j _
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Complex.coe_reAddGroupHom, map_sum, Complex.coe_reAddGroupHom]
  apply Finset.sum_nonneg
  intro k _
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} {a : Label}

theorem ThirdData.ne_neg_one (d : S.ThirdData W σ a) (i : Label) (hi : i ≠ a) :
    S.phase W i ≠ -1 := by
  intro h
  have adj : Wᴴ = W^2 := by
    calc
      Wᴴ = Wᴴ * (W * W^2) := by rw [← pow_succ' W 2, d.periodic, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, d.unit, one_mul]
  have hadj : (W^2)ᴴ = W := by rw [← adj, conjTranspose_conjTranspose]
  have hh : (thirdAverage W)ᴴ = thirdAverage W := by
    rw [thirdAverage, conjTranspose_smul, conjTranspose_add, conjTranspose_add,
      conjTranspose_one, adj, hadj, add_assoc, add_comm (W^2), ← add_assoc]
    simp
  have hpa : thirdAverage W * S.P a = S.P a := by
    rw [thirdAverage, smul_mul_assoc, Matrix.add_mul, Matrix.add_mul, one_mul, sq,
      Matrix.mul_assoc, d.on_fixed, d.on_fixed, show (3 : ℂ) = 1+1+1 by norm_num]
    rw [show S.P a + S.P a + S.P a = ((1 : ℂ)+1+1) • S.P a by
      rw [add_smul, add_smul, one_smul], smul_smul]
    norm_num
  have hap : S.P a * thirdAverage W = S.P a := by
    simpa only [conjTranspose_mul, S.P_hermitian, hh] using congrArg conjTranspose hpa
  have hd : (thirdAverage W - S.P a) * (thirdAverage W - S.P a) =
      thirdAverage W - S.P a := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, third_idem d.periodic, hpa, hap,
      S.P_idem, sub_self, sub_zero]
  have hn := S.projection_probability _ (by rw [conjTranspose_sub, hh, S.P_hermitian]) hd i
  have hq : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0)
  have f : (W * S.P i).trace = -(Real.sqrt 5 : ℂ)/5 := by
    unfold phase at h
    linear_combination (Real.sqrt 5 : ℂ)/5*h - (W * S.P i).trace/5*hq
  have g : (W^2 * S.P i).trace = -(Real.sqrt 5 : ℂ)/5 := by
    rw [← adj, trace_mul_comm, ← S.P_hermitian i, ← conjTranspose_mul, trace_conjTranspose, f]
    simp
  rw [Matrix.sub_mul, trace_sub, S.tr_pair, if_neg hi.symm, thirdAverage, smul_mul_assoc,
    trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.add_mul, one_mul, trace_add, trace_add,
    S.tr_P, f, g] at hn
  norm_num [Complex.div_re,Complex.normSq_ofNat] at hn
  nlinarith [Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0), Real.sqrt_nonneg (5:ℝ)]

theorem ThirdData.sign (d : S.ThirdData W σ a) (ho : orderOf σ = 3)
    (hs : (∏ i ∈ thirdReps σ, S.phase W i)^2 = 1) :
    (∏ i ∈ thirdReps σ, S.phase W i) = 1 := by
  rcases sq_eq_one_iff.mp hs with e | e
  · exact e
  have f := d.factor ho (-1)
  rw [e, show thirdPoly (Real.sqrt 5) (-1) (-1) = 0 by unfold thirdPoly; ring] at f
  obtain ⟨i,hi,h⟩ := Finset.prod_eq_zero_iff.mp f
  exact (d.ne_neg_one i (fun r => (d.five ho).2.1 (r ▸ hi)) (sub_eq_zero.mp h).symm).elim

end Sic4.SIC
