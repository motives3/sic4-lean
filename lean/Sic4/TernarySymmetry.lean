import Sic4.TernaryLift
import Sic4.Classification
import Sic4.TernaryModelAction

/-! Recognition by reduction. The permutation here is a property of the
residue data. Its action on the complex lines is a conclusion. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail Matrix

variable {F : Type} [Field F] {A : Matrix Label Label F}

def PreservesPaths (A : Matrix Label Label F) (σ : Equiv.Perm Label) : Prop :=
  ∀ x z y, pathRatio A x z y = pathRatio A (σ x) (σ z) (σ y)

theorem pathRatio_chartGram (S : SIC) (a x z y : Label) :
    pathRatio (S.chartGram a) x z y = S.chartGram x z y := by
  simp only [pathRatio,chartGram,of_apply]
  have e := S.overlap_nonzero
  field_simp [e]

theorem pathRatio_transpose (A : Matrix Label Label F) (x z y : Label) :
    pathRatio Aᵀ x z y = pathRatio A y z x := by
  simp only [pathRatio, transpose_apply,mul_comm]

theorem PathRigid.transpose (r : PathRigid A) : PathRigid Aᵀ := by
  intro h skew p x z y
  have v (x y) : ∑ u, pathRatio A x u y * (h u x + h y u - h y x) = 0 := by
    simpa only [pathRatio_transpose,add_comm] using p y x
  rw [add_comm]
  exact r (fun x y => h y x) (fun u v => skew v u) v y z x

variable {V : ValuationSubring ℂ} {a : Label} {B : Matrix Label Label (ResidueField V)}
    {S : SIC}

theorem reduces_at (red : ∀ i j, Reduces V (S.chartGram a i j) (B i j))
    (nz : ∀ i j, B i j ≠ 0) (x z y : Label) :
    Reduces V (S.chartGram x z y) (pathRatio B x z y) := by
  rw [← S.pathRatio_chartGram a]
  exact ((red x z).mul (red z y)).div (red x y) (nz x y)

/-- Every symmetry of a rigid reduction lifts to the same permutation.
The permutation may move the chosen anchor. -/
theorem symmetry_iff_reduced (red : ∀ i j, Reduces V (S.chartGram a i j) (B i j))
    (nz : ∀ i j, B i j ≠ 0) (rig : PathRigid B) (σ : Equiv.Perm Label) :
    σ ∈ S.symmetryGroup ↔ PreservesPaths B σ := by
  constructor
  · intro hs x z y
    have r := reduces_at red nz (σ x) (σ z) (σ y)
    rw [Walsh.chart_covariant hs] at r
    exact (reduces_at red nz x z y).unique r
  · intro p
    let H := (S.chartGram (σ a)).submatrix σ σ
    have hh : H ∈ shapeChart a := by
      have m := S.chartGram_mem (σ a)
      exact ⟨(rank_submatrix_le σ σ _).trans m.1,fun i => m.2.1 (σ i),
        fun i j ne => m.2.2.1 _ _ (σ.injective.ne ne),fun j => m.2.2.2 (σ j)⟩
    have h (i j) : Reduces V (H i j) (B i j) := by
      have r := reduces_at red nz (σ a) (σ i) (σ j)
      rw [← p a i j,(reduces_at red nz a i j).unique (red i j)] at r
      exact r
    have e := lift_unique (S.chartGram_mem a) hh red h nz rig
    apply (S.mem_symmetryGroup_iff_triple σ a).mpr
    intro i j
    simp only [chart_triple,Equiv.apply_eq_iff_eq,e,H,submatrix_apply]

theorem standard_of_rigid_symmetry
    (red : ∀ i j, Reduces V (S.chartGram a i j) (B i j))
    (nz : ∀ i j, B i j ≠ 0) (rig : PathRigid B)
    {σ : Equiv.Perm Label} (p : PreservesPaths B σ) (ne : σ ≠ 1) :
    S.IsStandard :=
  S.standard_of_symmetry σ ((symmetry_iff_reduced red nz rig σ).mpr p) ne

end Sic4.SIC
