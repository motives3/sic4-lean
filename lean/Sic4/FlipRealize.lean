import Sic4.SignRows
import Sic4.ReciprocalRank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A Hermitian reciprocal array is the Gram matrix of a physical SIC.
The columns divided by two already have the required Gram matrix.
Orthonormal coordinates on their span reduce the ambient dimension to four. -/

namespace Sic4.SIC
open Matrix WithLp
open scoped Matrix

private theorem orthonormal_coordinates (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (size : Module.finrank ℂ V = 4) :
    ∃ f : V → Vec, ∀ x y, overlap (f x) (f y) = inner ℂ x y := by
  let e : V ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    ((stdOrthonormalBasis ℂ V).reindex (finCongr size)).repr
  refine ⟨fun x => ofLp (e x), fun x y => ?_⟩
  rw [overlap, dotProduct_comm]
  exact e.inner_map_map x y

private theorem column_coordinates (T : Matrix Label Label ℂ) (rank : T.rank = 4) :
    ∃ v : Label → Vec, ∀ i j, overlap (v i) (v j) = (Tᴴ * T) i j := by
  let e : (Label → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ Label :=
    (WithLp.linearEquiv 2 ℂ (Label → ℂ)).symm
  let V : Submodule ℂ (EuclideanSpace ℂ Label) :=
    (LinearMap.range T.mulVecLin).map e.toLinearMap
  have size : Module.finrank ℂ V = 4 :=
    (e.finrank_map_eq (LinearMap.range T.mulVecLin)).trans rank
  letI : InnerProductSpace ℂ (EuclideanSpace ℂ Label) :=
    PiLp.innerProductSpace (fun _ : Label => ℂ)
  letI : InnerProductSpace ℂ V := Submodule.innerProductSpace V
  obtain ⟨f,hf⟩ := orthonormal_coordinates V size
  have mem (i : Label) : e (T.col i) ∈ V := by
    refine ⟨T.col i, ?_, rfl⟩
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨i,rfl⟩
  let c (i : Label) : V := ⟨e (T.col i),mem i⟩
  refine ⟨fun i => f (c i), fun i j => ?_⟩
  rw [hf]
  change T.col j ⬝ᵥ star (T.col i) = (Tᴴ * T) i j
  rw [dotProduct_comm]
  rfl

/-- Positivity and rank four follow from the reciprocal identities,
the rank upper bound and Hermitian symmetry. -/
theorem realize_reciprocal (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (herm : Tᴴ = T) : ∃ U : SIC, U.signGram = T := by
  obtain ⟨R,e⟩ := Reciprocal.of_gram_rank_le T rt diag pair (by norm_num)
  have rank : T.rank = 4 := e ▸ R.gram_rank
  have sq : T * T = (4 : ℂ) • T := by
    rw [← e]
    ext i j
    exact R.gram_square R.forced_angle i j
  obtain ⟨w,hw⟩ := column_coordinates T rank
  let v (i : Label) := (1/2 : ℂ) • w i
  have gram (i j) : overlap (v i) (v j) = T i j := by
    have hs : star (v i) = (1/2 : ℂ) • star (w i) := by
      funext k
      simp [v]
    rw [overlap,hs,show v j = (1/2 : ℂ) • w j from rfl,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,← overlap,hw,herm,sq,smul_apply,smul_eq_mul]
    ring
  have angle (i j : Label) (ij : i ≠ j) : Complex.normSq (overlap (v i) (v j)) = 1/5 := by
    have adj : star (T i j) = T j i := congrFun (congrFun herm j) i
    rw [gram]
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,← Complex.star_def,adj,mul_comm,pair i j ij]
    norm_num
  exact ⟨⟨v,fun i => (gram i i).trans (diag i),angle⟩, Matrix.ext gram⟩

end Sic4.SIC
