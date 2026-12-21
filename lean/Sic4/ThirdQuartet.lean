import Sic4.QuartetDef
import Sic4.ThirdRoots

/-! A triplet of phase one and the fixed line give a positive quartet.
Dephasing at the fixed line makes the normalized lift permute actual vectors. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) (a : Label)

private def markPhase (i : Label) : ℂ :=
  if i = a then 1 else (Real.sqrt 5 : ℂ) * overlap (S.v i) (S.v a)

private theorem markPhase_unit (i : Label) : Complex.normSq (S.markPhase a i) = 1 := by
  unfold markPhase
  split
  · exact map_one _
  · rename_i h
    rw [map_mul, S.angle i a h, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num

private theorem markPhase_cancel (i : Label) :
    star (S.markPhase a i) * S.markPhase a i = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, markPhase_unit, Complex.ofReal_one]

/-- Every off-diagonal entry in row a is real and positive. -/
def dephaseAt : SIC where
  v i := S.markPhase a i • S.v i
  unit i := by
    have h : star (S.markPhase a i • S.v i) = star (S.markPhase a i) • star (S.v i) :=
      by funext j; simp
    rw [overlap, h, smul_dotProduct, dotProduct_smul,
      show star (S.v i) ⬝ᵥ S.v i = 1 from S.unit i,
      smul_eq_mul, smul_eq_mul, mul_one, markPhase_cancel]
  angle i j hij := by
    have h : star (S.markPhase a i • S.v i) = star (S.markPhase a i) • star (S.v i) :=
      by funext k; simp
    rw [overlap, h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, Complex.star_def, Complex.normSq_conj, markPhase_unit,
      markPhase_unit, one_mul, one_mul]
    exact S.angle i j hij

theorem dephase_equivalent : S.EquivalentVia (S.dephaseAt a) 1 := by
  refine ⟨1, by simp, fun i => ⟨star (S.markPhase a i), ?_, ?_⟩⟩
  · rw [Complex.star_def, Complex.normSq_conj, markPhase_unit]
  · change (1 : Mat) *ᵥ S.v i = star (S.markPhase a i) • S.markPhase a i • S.v i
    rw [one_mulVec, smul_smul, markPhase_cancel, one_smul]

theorem dephase_projector (i : Label) : (S.dephaseAt a).P i = S.P i := by
  change vecMulVec (S.markPhase a i • S.v i) (star (S.markPhase a i • S.v i)) = S.P i
  have h : star (S.markPhase a i • S.v i) = star (S.markPhase a i) • star (S.v i) :=
    by funext j; simp
  rw [h, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, markPhase_cancel, one_smul, P]

theorem dephase_row (i : Label) (hi : i ≠ a) :
    overlap ((S.dephaseAt a).v a) ((S.dephaseAt a).v i) = (Real.sqrt 5 : ℂ)/5 := by
  change overlap (S.markPhase a a • S.v a) (S.markPhase a i • S.v i) = _
  rw [markPhase, if_pos rfl, one_smul, markPhase, if_neg hi, overlap, dotProduct_smul,
    smul_eq_mul, overlap, Matrix.star_dotProduct (S.v a) (S.v i), mul_assoc,
    Complex.star_def, Complex.mul_conj]
  change (Real.sqrt 5 : ℂ) * (Complex.normSq (overlap (S.v i) (S.v a)) : ℂ) = _
  rw [S.angle i a hi]
  push_cast
  ring

private theorem dephase_vec (i : Label) (hi : i ≠ a) :
    (S.dephaseAt a).v i = (Real.sqrt 5 : ℂ) • ((S.P i) *ᵥ S.v a) := by
  change S.markPhase a i • S.v i = _
  rw [markPhase, if_neg hi, P, vecMulVec_mulVec, ← smul_smul]
  congr 1
  funext k
  exact mul_comm _ _

variable {S a} {W : Mat} {σ : Equiv.Perm Label}

theorem ThirdData.dephased_action (d : S.ThirdData W σ a) (i : Label) :
    W *ᵥ (S.dephaseAt a).v i = (S.dephaseAt a).v (σ i) := by
  have hfa : σ a = a := (Finset.mem_filter.mp (show a ∈ fixed σ by simp [d.fixed_set])).2
  have fix : W *ᵥ S.v a = S.v a := by
    have ha : S.P a *ᵥ S.v a = S.v a := by
      rw [P, vecMulVec_mulVec, show star (S.v a) ⬝ᵥ S.v a = 1 from S.unit a]
      simp
    rw [← ha, mulVec_mulVec, d.on_fixed]
  by_cases hi : i = a
  · subst i
    rw [hfa]
    simpa [dephaseAt, markPhase] using fix
  have hi' : σ i ≠ a := fun e => hi (σ.injective (e.trans hfa.symm))
  rw [dephase_vec _ _ i hi, dephase_vec _ _ _ hi', mulVec_smul, mulVec_mulVec,
    d.action, ← mulVec_mulVec, fix]

private theorem ThirdData.edge (d : S.ThirdData W σ a) (i : Label) (h : S.phase W i = 1) :
    overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v (σ i)) = (Real.sqrt 5 : ℂ)/5 := by
  rw [phase, ← S.dephase_projector a i, P, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    d.dephased_action] at h
  have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold overlap
  linear_combination (Real.sqrt 5 : ℂ) / 5 * h -
    (star ((S.dephaseAt a).v i) ⬝ᵥ (S.dephaseAt a).v (σ i)) / 5 * hq

private theorem reverse {x y : Vec} (h : overlap x y = (Real.sqrt 5 : ℂ)/5) :
    overlap y x = (Real.sqrt 5 : ℂ)/5 := by
  rw [overlap, Matrix.star_dotProduct]
  change star (overlap x y) = _
  rw [h]
  simp [Complex.star_def]

theorem ThirdData.positive (d : S.ThirdData W σ a) (ho : orderOf σ = 3) :
    (S.dephaseAt a).PositiveQuartet := by
  obtain ⟨i, hi, h⟩ := d.one_triplet ho
  have fix : σ a = a := (Finset.mem_filter.mp (show a ∈ fixed σ by simp [d.fixed_set])).2
  have moving : i ≠ a := by
    intro he
    subst i
    simp [thirdReps, fix] at hi
  have mv (k : Label) (hk : k ≠ a) : σ k ≠ a := fun e => hk (σ.injective (e.trans fix.symm))
  have ai := S.dephase_row a i moving
  have aj := S.dephase_row a (σ i) (mv _ moving)
  have ak := S.dephase_row a (σ (σ i)) (mv _ (mv _ moving))
  have ij := d.edge i h
  have jk := d.edge (σ i) ((d.invariant i).trans h)
  have ki := d.edge (σ (σ i)) ((d.invariant (σ i)).trans ((d.invariant i).trans h))
  have cub : σ (σ (σ i)) = i := by
    change (σ ^ 3) i = i
    rw [← ho, pow_orderOf_eq_one]
    rfl
  rw [cub] at ki
  let b : Fin 4 → Label := ![a, i, σ i, σ (σ i)]
  have edges (x y : Fin 4) (hne : x ≠ y) :
      overlap ((S.dephaseAt a).v (b x)) ((S.dephaseAt a).v (b y)) = (Real.sqrt 5 : ℂ)/5 := by
    fin_cases x <;> fin_cases y
    · exact (hne rfl).elim
    · exact ai
    · exact aj
    · exact ak
    · exact reverse ai
    · exact (hne rfl).elim
    · exact ij
    · exact reverse ki
    · exact reverse aj
    · exact reverse ij
    · exact (hne rfl).elim
    · exact jk
    · exact reverse ak
    · exact ki
    · exact reverse jk
    · exact (hne rfl).elim
  refine ⟨b, ?_, edges⟩
  intro x y he
  by_contra hn
  have e := edges x y hn
  rw [he, (S.dephaseAt a).unit] at e
  have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hh : (Real.sqrt 5 : ℂ) = 5 := by linear_combination -5 * e
  rw [hh] at hq
  norm_num at hq

theorem positive_of_third (S : SIC) (σ : Equiv.Perm Label)
    (h : σ ∈ S.symmetryGroup) (ho : orderOf σ = 3) :
    ∃ T : SIC, S.EquivalentVia T 1 ∧ T.PositiveQuartet := by
  obtain ⟨a, W, d⟩ := S.third_structure h ho
  exact ⟨S.dephaseAt a, S.dephase_equivalent a, d.positive ho⟩

end Sic4.SIC
