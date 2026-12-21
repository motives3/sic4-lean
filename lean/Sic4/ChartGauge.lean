import Sic4.ShapeFiniteness
import Sic4.Cartan

/-! Diagonal similarity classes of the unrestricted reciprocal variety.
The section uses neither an involution on the field nor Hermitian positivity. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

def rawShapes : Set (Matrix Label Label ℂ) :=
  {G | G.rank ≤ 4 ∧ (∀ i, G i i = 1) ∧ ∀ i j, i ≠ j → G i j * G j i = 1/5}

def normalizeAt (a : Label) (G : Matrix Label Label ℂ) : Matrix Label Label ℂ :=
  Matrix.of fun i j => G a i * G i j / G a j

variable {G H : Matrix Label Label ℂ} (a : Label)

theorem raw_nonzero (hg : G ∈ rawShapes) (i j : Label) : G i j ≠ 0 := by
  by_cases e : i = j
  · rw [e,hg.2.1]; exact one_ne_zero
  exact left_ne_zero_of_mul (show G i j * G j i ≠ 0 by rw [hg.2.2 i j e]; norm_num)

/-- A unique choice of representative for the entire diagonal similarity orbit. -/
theorem normalizeAt_mem (hg : G ∈ rawShapes) : normalizeAt a G ∈ shapeChart a := by
  have hn := raw_nonzero hg a
  refine ⟨?_, ?_, ?_, ?_⟩
  · have H : normalizeAt a G =
        diagonal (G a) * G * diagonal (fun i => (G a i)⁻¹) := by
      ext i j
      simp only [normalizeAt,of_apply,mul_diagonal,diagonal_mul,div_eq_mul_inv]
    rw [H]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hg.1)
  · intro i
    simp [normalizeAt,hg.2.1,hn]
  · intro i j e
    simp only [normalizeAt,of_apply]
    rw [← hg.2.2 i j e]
    have hi := hn i
    have hj := hn j
    field_simp
  · intro j
    simp [normalizeAt,hg.2.1,hn]

theorem normalizeAt_eq_iff (hg : G ∈ rawShapes) (hh : H ∈ rawShapes) :
    normalizeAt a G = normalizeAt a H ↔ Reciprocal.gaugeRelated G H := by
  have hn := raw_nonzero hg a
  have hm := raw_nonzero hh a
  constructor
  · intro h
    refine ⟨fun i => H a i / G a i,fun i => div_ne_zero (hm i) (hn i),fun i j => ?_⟩
    have t : G a i * G i j / G a j = H a i * H i j / H a j := congrArg (fun M => M i j) h
    have hi := hn i
    have hj := hn j
    have ti := hm i
    have tj := hm j
    field_simp at t ⊢
    linear_combination t
  · rintro ⟨z,hz,h⟩
    ext i j
    simp only [normalizeAt,of_apply,h]
    have za := hz a
    have zi := hz i
    have zj := hz j
    have tj := hm j
    field_simp

theorem normalizeAt_fixed (hg : G ∈ shapeChart a) : normalizeAt a G = G := by
  ext i j
  simp [normalizeAt,hg.2.2.2]

theorem finite_chart_iff_finite_classes :
    (shapeChart a).Finite ↔ ∃ B : Set (Matrix Label Label ℂ), B.Finite ∧
      B ⊆ rawShapes ∧ ∀ G ∈ rawShapes, ∃ H ∈ B, Reciprocal.gaugeRelated G H := by
  have inc : shapeChart a ⊆ rawShapes := fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  constructor
  · intro h
    refine ⟨shapeChart a,h,inc,fun G hg => ?_⟩
    have nh := normalizeAt_mem a hg
    exact ⟨normalizeAt a G,nh,(normalizeAt_eq_iff a hg (inc nh)).mp
      (normalizeAt_fixed a nh).symm⟩
  · rintro ⟨B,hf,hs,hh⟩
    apply (hf.image (normalizeAt a)).subset
    intro G hg
    obtain ⟨H,hh',e⟩ := hh G (inc hg)
    exact ⟨H,hh',((normalizeAt_eq_iff a (inc hg) (hs hh')).mpr e).symm.trans
      (normalizeAt_fixed a hg)⟩

end Sic4.SIC
