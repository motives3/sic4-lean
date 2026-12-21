import Sic4.GroupAction

/-! Marked triple products recognize unitary equivalence. There are no
genericity assumptions on the labels, and one mark suffices. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S T : SIC) (σ : Equiv.Perm Label)

/-- The cyclic Gram product, including repeated labels. -/
def triple (a i j : Label) : ℂ :=
  overlap (S.v a) (S.v i) * overlap (S.v i) (S.v j) * overlap (S.v j) (S.v a)

/-- The unitary carries line i of the first SIC to line σ(i) of the second. -/
def EquivalentVia : Prop :=
  ∃ U : Mat, Uᴴ * U = 1 ∧ ∀ i, ∃ c : ℂ, Complex.normSq c = 1 ∧
    U *ᵥ S.v i = c • T.v (σ i)

theorem overlap_nonzero (i j : Label) : overlap (S.v i) (S.v j) ≠ 0 := by
  by_cases h : i = j
  · rw [h, S.unit]
    exact one_ne_zero
  intro he
  have hn := S.angle i j h
  rw [he, map_zero] at hn
  norm_num at hn

private theorem scale_overlap (x y : Vec) (z w : ℂ) :
    overlap (z • x) (w • y) = star z * w * overlap x y := by
  have h : star (z • x) = star z • star x := by funext i; simp
  rw [overlap, overlap, h, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem star_overlap (x y : Vec) : star (overlap x y) = overlap y x := by
  rw [overlap, overlap, ← Matrix.star_dotProduct]

theorem triple_trace (a i j : Label) :
    S.triple a i j = (S.P a * S.P i * S.P j).trace := by
  rw [P, P, P, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (S.v a)]
  unfold triple overlap
  ring

private theorem phase_outer (v : Vec) (c : ℂ) (hc : Complex.normSq c = 1) :
    vecMulVec (c • v) (star (c • v)) = vecMulVec v (star v) := by
  have h : star (c • v) = star c • star v := by funext i; simp
  have hn : c * star c = 1 := by rw [Complex.star_def, Complex.mul_conj, hc, Complex.ofReal_one]
  rw [h, smul_vecMulVec, vecMulVec_smul, smul_smul, hn, one_smul]

private theorem unitary_of_action (U : Mat)
    (action : ∀ i, ∃ c : ℂ, Complex.normSq c = 1 ∧ U *ᵥ S.v i = c • T.v (σ i)) :
    Uᴴ * U = 1 ∧ ∀ i, U * S.P i * Uᴴ = T.P (σ i) := by
  have p (i : Label) : U * S.P i * Uᴴ = T.P (σ i) := by
    obtain ⟨c, hc, he⟩ := action i
    rw [P, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, he, phase_outer _ c hc, P]
  refine ⟨?_, p⟩
  have h : (4 : ℂ) • (U * Uᴴ) = (4 : ℂ) • (1 : Mat) := by
    calc
      _ = U * (∑ i, S.P i) * Uᴴ := by
        rw [S.tight, Matrix.mul_smul, mul_one, Matrix.smul_mul]
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        simp only [p, Equiv.sum_comp σ T.P, T.tight]
  rw [Matrix.mul_eq_one_comm]
  exact (smul_right_injective Mat (show (4 : ℂ) ≠ 0 by norm_num)) h

/-- Synthesis of the intertwiner from the dephased Gram matrix. -/
theorem equivalentVia_of_gram (z : Label → ℂ)
    (h : ∀ i j, overlap (z i • T.v (σ i)) (z j • T.v (σ j)) = overlap (S.v i) (S.v j)) :
    S.EquivalentVia T σ := by
  let y (i : Label) := z i • T.v (σ i)
  have hn (i : Label) : Complex.normSq (z i) = 1 := by
    have hh := h i i
    rw [scale_overlap, T.unit, S.unit, mul_one, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self] at hh
    exact_mod_cast hh
  let A (i : Label) : Mat := vecMulVec (y i) (star (S.v i))
  have ha (i j : Label) : A i *ᵥ S.v j = T.P (σ i) *ᵥ y j := by
    have hp : T.P (σ i) = vecMulVec (y i) (star (y i)) := (phase_outer _ _ (hn i)).symm
    have hg : star (y i) ⬝ᵥ y j = star (S.v i) ⬝ᵥ S.v j := h i j
    rw [hp, vecMulVec_mulVec, vecMulVec_mulVec, hg]
  let U : Mat := (1/4 : ℂ) • ∑ i, A i
  have act (j : Label) : U *ᵥ S.v j = y j := by
    unfold U
    rw [smul_mulVec, Matrix.sum_mulVec]
    simp only [ha, ← Matrix.sum_mulVec, Equiv.sum_comp σ T.P, T.tight,
      smul_mulVec, one_mulVec, smul_smul]
    norm_num
  have action (i : Label) : ∃ c : ℂ, Complex.normSq c = 1 ∧ U *ᵥ S.v i = c • T.v (σ i) :=
    ⟨z i, hn i, act i⟩
  exact ⟨U, (S.unitary_of_action T σ U action).1, action⟩

theorem equivalentVia_iff_triple (a : Label) :
    S.EquivalentVia T σ ↔ ∀ i j, S.triple a i j = T.triple (σ a) (σ i) (σ j) := by
  constructor
  · rintro ⟨U, hu, act⟩ i j
    have p := (S.unitary_of_action T σ U act).2
    rw [S.triple_trace, T.triple_trace, ← p, ← p, ← p]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu, one_mul]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc, hu, mul_one]
  · intro h
    let z (i : Label) := overlap (T.v (σ i)) (T.v (σ a)) / overlap (S.v i) (S.v a)
    have dephase (i : Label) :
        z i * overlap (S.v i) (S.v a) = overlap (T.v (σ i)) (T.v (σ a)) :=
      div_mul_cancel₀ _ (S.overlap_nonzero i a)
    have dephase' (i : Label) :
        overlap (S.v a) (S.v i) * star (z i) = overlap (T.v (σ a)) (T.v (σ i)) := by
      simpa only [StarMul.star_mul, star_overlap] using congrArg star (dephase i)
    apply S.equivalentVia_of_gram T σ z
    intro i j
    rw [scale_overlap]
    apply mul_left_cancel₀ (S.overlap_nonzero a i)
    apply mul_right_cancel₀ (S.overlap_nonzero j a)
    have he := h i j
    unfold triple at he
    rw [← dephase' i, ← dephase j] at he
    linear_combination -he

theorem mem_symmetryGroup_iff_triple (a : Label) :
    σ ∈ S.symmetryGroup ↔ ∀ i j, S.triple a i j = S.triple (σ a) (σ i) (σ j) :=
  S.equivalentVia_iff_triple S σ a

def defect (a : Label) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (S.triple a i j - S.triple (σ a) (σ i) (σ j))

theorem defect_eq_zero_iff (a : Label) : S.defect σ a = 0 ↔ σ ∈ S.symmetryGroup := by
  rw [S.mem_symmetryGroup_iff_triple]
  constructor
  · intro h i j
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp h i (Finset.mem_univ _)
    have entry := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Complex.normSq_nonneg _)).mp row j (Finset.mem_univ _)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp entry)
  · intro h
    simp [defect, h]

end Sic4.SIC
