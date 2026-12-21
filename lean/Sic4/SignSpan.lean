import Sic4.SignRows
import Sic4.FourierPivot
import Sic4.ShapeFiniteness

/-! Gram pivots for sign comparisons. The rank estimate for a common pair
uses only the SIC angles. Recovery from four labels requires independence
of the corresponding four vectors. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix ComplexOrder

def FullSpark4 (S : SIC) : Prop :=
  ∀ p : Fin 4 → Label, Function.Injective p → LinearIndependent ℂ (S.v ∘ p)

variable {S : SIC}

/-- The principal Gram matrix of an independent quadruple is invertible. -/
theorem signGram_four_isUnit (p : Fin 4 → Label) (ind : LinearIndependent ℂ (S.v ∘ p)) :
    IsUnit (S.signGram.submatrix p p) := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := .of fun k i => S.v (p i) k
  have hu : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.mp ind
  have e : S.signGram.submatrix p p = Aᴴ * A := by ext i j; rfl
  rw [e]
  have hs : IsUnit (star A) := isUnit_star.mpr hu
  exact hs.mul hu

/-- A row scaling and a matching column on a full-rank block determine
the remaining corner. No Hermitian condition on the second matrix is needed. -/
theorem FullSpark4.pivot (fs : S.FullSpark4) (T : Matrix Label Label ℂ)
    (rt : T.rank ≤ 4) (p : Fin 4 → Label) (inj : Function.Injective p)
    (block : ∀ i j, T (p i) (p j) = S.signGram (p i) (p j))
    (x y : Label) (α : ℂ) (row : ∀ i, T x (p i) = α * S.signGram x (p i))
    (col : ∀ i, T (p i) y = S.signGram (p i) y) : T x y = α * S.signGram x y := by
  have e : T.submatrix p p = S.signGram.submatrix p p := Matrix.ext block
  have rk : (S.signGram.submatrix p p).rank = 4 := by
    rw [rank_of_isUnit _ (signGram_four_isUnit p (fs p inj)), Fintype.card_fin]
  obtain ⟨a, ha⟩ := FourierPivot.column_lift T p p (by rw [e, rk]; exact rt) y
  obtain ⟨b, hb⟩ := FourierPivot.column_lift S.signGram p p
    (by rw [rk]; exact S.signGram_rank) y
  have eq : a = b := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr (signGram_four_isUnit p (fs p inj)))
    funext i
    change (fun j => S.signGram (p i) (p j)) ⬝ᵥ a =
      (fun j => S.signGram (p i) (p j)) ⬝ᵥ b
    rw [hb, ← funext (block i), ha, col]
  rw [← ha x, eq, ← hb x, funext row]
  exact smul_dotProduct α (fun j => S.signGram x (p j)) b

/-- Agreement on two distinct rows and columns leaves a difference of rank
at most four, even without the full-spark hypothesis. -/
theorem sign_pair_rank (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    {a b : Label} (ab : a ≠ b)
    (row : ∀ j, S.signGram a j = T a j ∧ S.signGram b j = T b j)
    (col : ∀ j, S.signGram j a = T j a ∧ S.signGram j b = T j b) :
    (S.signGram - T).rank ≤ 4 := by
  let s : Finset Label := {a,b}
  have rows : ∀ i ∈ s, ∀ j, S.signGram i j = T i j := by
    intro i hi j
    rcases (show i = a ∨ i = b by simpa [s] using hi) with rfl | rfl
    · exact (row j).1
    · exact (row j).2
  have cols : ∀ i ∈ s, ∀ j, S.signGram j i = T j i := by
    intro i hi j
    rcases (show i = a ∨ i = b by simpa [s] using hi) with rfl | rfl
    · exact (col j).1
    · exact (col j).2
  let B : Matrix (Fin 4) s ℂ := .of fun k i => S.v i.val k
  let q : Fin 2 → s := ![⟨a, by simp [s]⟩, ⟨b, by simp [s]⟩]
  let A := B.submatrix (Equiv.refl (Fin 4)) q
  have det : (Aᴴ * A).det ≠ 0 := by
    rw [det_fin_two]
    change overlap (S.v a) (S.v a) * overlap (S.v b) (S.v b) -
      overlap (S.v a) (S.v b) * overlap (S.v b) (S.v a) ≠ 0
    rw [S.unit, S.unit, S.overlap_reciprocal, if_neg ab]
    norm_num
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  have low : 2 ≤ B.rank := by
    have h : Aᵀ.rank ≤ Bᵀ.rank := rank_submatrix_le q (Equiv.refl (Fin 4)) Bᵀ
    rw [rank_transpose, rank_transpose, ← rank_conjTranspose_mul_self A,
      rank_of_isUnit _ hu, Fintype.card_fin] at h
    exact h
  have bound : (S.signGram - T).rank + 2 * B.rank ≤ 8 :=
    (S.common_rank_bound T s rows cols).trans (Nat.add_le_add S.signGram_rank rt)
  omega

end Sic4.SIC
