import Sic4.TernarySign

/-! The sign of the physical square root at three can be read from
the path set without reference to a particular labelling. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing Walsh FourierTail

variable {V : ValuationSubring ℂ} [CharP (ResidueField V) 3] {a : Label}
    {B : Matrix Label Label (ResidueField V)} {S : SIC}

theorem matched_sign {t j : ResidueField V} {e : Equiv.Perm Label}
    (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1)
    (eq : ∀ x y, B x y = modelChart t j (e a) (e x) (e y)) :
    PathSign B (t^2-2) := by
  obtain ⟨g,_,nz⟩ := all_reference_models V hj ht
  obtain ⟨⟨x,z,y,p⟩,ne⟩ := model_sign hj ht g
  have r := reference_ratio nz eq
  refine ⟨⟨e.symm x,e.symm z,e.symm y,?_⟩,fun i u k => ?_⟩
  · rw [r,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,p]
  · rw [r]
    exact ne _ _ _

theorem standard_path_sign (std : S.IsStandard)
    (red : ∀ x y, Reduces V (S.chartGram a x y) (B x y)) :
    ∃ s, Reduces V (Real.sqrt 5 : ℂ) s ∧ s^2 = -1 ∧ PathSign B s := by
  obtain ⟨e,he⟩ := std
  obtain ⟨t,j,htr,hjr,hj,hs,ht,hn⟩ := model_parameters_three V
  have gm (x y) : Reduces V (overlap (standard.v x) (standard.v y)) (modelGram t j x y) := by
    rw [standard_gram]
    exact reduce_modelGram htr hjr hn x y
  refine ⟨_,hs,ht,matched_sign (a := a) (e := e) hj ht (fun x y => ?_)⟩
  have tr := (S.equivalentVia_iff_triple standard e a).mp he x y
  simp only [chart_triple,Equiv.apply_eq_iff_eq] at tr
  have same := mul_right_cancel₀ (by split <;> norm_num) tr
  have r := red x y
  rw [same] at r
  exact r.unique (((gm _ _).mul (gm _ _)).div (gm _ _) (modelGram_nonzero V gm _ _))

/-- The extra Frobenius sign admitted by the algebraic chart does not
occur on the physical orbit at a fixed place. -/
theorem physical_sign {t j : ResidueField V} {e : Equiv.Perm Label}
    (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1)
    (matchChart : ∀ x y, Reduces V (S.chartGram a x y) (modelChart t j (e a) (e x) (e y))) :
    Reduces V (Real.sqrt 5 : ℂ) (t^2-2) := by
  let R := (modelChart t j (e a)).submatrix e e
  have r (x y) : Reduces V (S.chartGram a x y) (R x y) := matchChart x y
  have eq (x y) : R x y = modelChart t j (e a) (e x) (e y) := rfl
  have std := (standard_iff_reference r).mpr ⟨t,j,e,hj,ht,eq⟩
  obtain ⟨s,hs,sq,_,avoid⟩ := standard_path_sign std r
  obtain ⟨⟨x,z,y,p⟩,_⟩ := matched_sign hj ht eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans ht.symm) with h|h
  · rwa [← h]
  · exact (avoid x z y (p.trans h.symm)).elim

end Sic4.SIC
