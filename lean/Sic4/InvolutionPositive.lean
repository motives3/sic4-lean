import Sic4.InvolutionAction
import Sic4.ThirdQuartet

/-! A vanishing light component between two representatives on the positive
side of an involution forces a positive quartet. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

private theorem projector_apply (T : SIC) (k : Label) (v : Vec) :
    T.P k *ᵥ v = overlap (T.v k) v • T.v k := by
  rw [P, vecMulVec_mulVec, overlap]
  funext l
  exact mul_comm _ _

private theorem flip_edge {x y : Vec} (h : overlap x y = rootFive/5) :
    overlap y x = rootFive/5 := by
  rw [overlap, Matrix.star_dotProduct]
  change star (overlap x y) = _
  rw [h]
  simp [rootFive, Complex.star_def]

private theorem quartet_of_edges (T : SIC) (a b c d : Label)
    (ab : overlap (T.v a) (T.v b) = rootFive/5)
    (ac : overlap (T.v a) (T.v c) = rootFive/5)
    (ad : overlap (T.v a) (T.v d) = rootFive/5)
    (bc : overlap (T.v b) (T.v c) = rootFive/5)
    (bd : overlap (T.v b) (T.v d) = rootFive/5)
    (cd : overlap (T.v c) (T.v d) = rootFive/5) :
    T.PositiveQuartet := by
  let f : Fin 4 → Label := ![a,b,c,d]
  have edges (x y : Fin 4) (hne : x ≠ y) :
      overlap (T.v (f x)) (T.v (f y)) = rootFive/5 := by
    fin_cases x <;> fin_cases y
    · exact (hne rfl).elim
    · exact ab
    · exact ac
    · exact ad
    · exact flip_edge ab
    · exact (hne rfl).elim
    · exact bc
    · exact bd
    · exact flip_edge ac
    · exact flip_edge bc
    · exact (hne rfl).elim
    · exact cd
    · exact flip_edge ad
    · exact flip_edge bd
    · exact flip_edge cd
    · exact (hne rfl).elim
  refine ⟨f, ?_, edges⟩
  intro x y he
  by_contra hn
  have e := edges x y hn
  rw [he, T.unit] at e
  have hh : rootFive = 5 := by linear_combination -5 * e
  have hq := sq_rootFive
  rw [hh] at hq
  norm_num at hq

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label}

theorem InvolutionData.positive_of_zero (d : S.InvolutionData W σ)
    (i j : Label) (hi : i ∈ S.pairReps W σ rootFive 1)
    (hj : j ∈ S.pairReps W σ rootFive 1) (hne : i ≠ j)
    (zero : S.component W (-1) i j = 0) :
    ∃ T : SIC, S.EquivalentVia T 1 ∧ T.PositiveQuartet := by
  let T := S.dephaseAt i
  have proj (k : Label) : T.P k = S.P k := S.dephase_projector i k
  have p (k : Label) : T.P k *ᵥ T.v k = T.v k := by
    rw [projector_apply, T.unit, one_smul]
  have ray (k : Label) : W *ᵥ T.v k = overlap (T.v (σ k)) (W *ᵥ T.v k) • T.v (σ k) := by
    rw [← projector_apply, proj, ← S.projector_action d.action, mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, d.unitary, Matrix.mul_one, ← proj, ← mulVec_mulVec, p]
  have pos (k : Label) (hk : k ∈ S.pairReps W σ rootFive 1) :
      overlap (T.v k) (W *ᵥ T.v k) = rootFive/5 := by
    have hh : S.signHalf W rootFive k = 1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    rw [signHalf, ← proj, P, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hh
    unfold overlap
    linear_combination rootFive/5 * hh -
      (star (T.v k) ⬝ᵥ (W *ᵥ T.v k)) / 5 * sq_rootFive
  have eq : overlap (T.v i) (W *ᵥ T.v j) = overlap (T.v i) (T.v j) := by
    have zero' : overlap (S.v i) (W *ᵥ S.v j) = overlap (S.v i) (S.v j) := by
      unfold component eigHalf overlap at zero
      rw [smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_smul,
        dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul] at zero
      unfold overlap
      linear_combination -2 * zero
    have scale (k : Label) : T.v k = overlap (S.v k) (T.v k) • S.v k := by
      rw [← projector_apply, ← proj, p]
    have hs : star (overlap (S.v i) (T.v i) • S.v i) =
        star (overlap (S.v i) (T.v i)) • star (S.v i) := by funext l; simp
    rw [scale i, scale j, mulVec_smul]
    unfold overlap at hs zero' ⊢
    rw [hs, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, zero']
  have ni : σ j ≠ i := by
    intro h
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    rw [← h, d.period] at h1
    exact lt_asymm h1 h2
  have ai : overlap (T.v i) (T.v (σ i)) = rootFive/5 := S.dephase_row i _ (d.free i)
  have aj : overlap (T.v i) (T.v j) = rootFive/5 := S.dephase_row i _ hne.symm
  have ak : overlap (T.v i) (T.v (σ j)) = rootFive/5 := S.dephase_row i _ ni
  have exact_ray (k : Label) (hk : overlap (T.v i) (W *ᵥ T.v k) = rootFive/5)
      (hm : overlap (T.v i) (T.v (σ k)) = rootFive/5) :
      W *ᵥ T.v k = T.v (σ k) := by
    have h : overlap (T.v (σ k)) (W *ᵥ T.v k) = 1 := by
      apply mul_right_cancel₀ (T.overlap_nonzero i (σ k))
      rw [one_mul, ← smul_eq_mul]
      change overlap (T.v (σ k)) (W *ᵥ T.v k) • (star (T.v i) ⬝ᵥ T.v (σ k)) = _
      rw [← dotProduct_smul, ← ray]
      exact hk.trans hm.symm
    rw [ray, h, one_smul]
  have ei := exact_ray i (pos i hi) ai
  have ej := exact_ray j (eq.trans aj) ak
  have bc : overlap (T.v (σ i)) (T.v j) = rootFive/5 := by
    rw [← ei, overlap, star_mulVec, d.hermitian, ← dotProduct_mulVec]
    exact eq.trans aj
  have bd : overlap (T.v (σ i)) (T.v (σ j)) = rootFive/5 := by
    rw [← ei, ← ej, overlap, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, d.unitary,
      one_mulVec]
    exact aj
  have cd := pos j hj
  rw [ej] at cd
  exact ⟨T, S.dephase_equivalent i, quartet_of_edges T i (σ i) j (σ j) ai aj ak bc bd cd⟩

end Sic4.SIC
