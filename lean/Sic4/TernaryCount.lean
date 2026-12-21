import Sic4.TernaryReferenceFiber

/-! Labelled physical reference matrices at a fixed place and mark. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail

def StandardImage (V : ValuationSubring ℂ) (a : Label) :
    Set (Matrix Label Label (ResidueField V)) :=
  {B | ∃ S : SIC, S.IsStandard ∧ ∀ x y, Reduces V (S.chartGram a x y) (B x y)}

private def renamed (e : Equiv.Perm Label) : SIC where
  v x := standard.v (e x)
  unit x := standard.unit (e x)
  angle x y h := standard.angle (e x) (e y) (e.injective.ne h)

private theorem renamed_equiv (e : Equiv.Perm Label) :
    (renamed e).EquivalentVia standard e := by
  apply ((renamed e).equivalentVia_iff_triple standard e 0).mpr
  intro x y
  rfl

variable (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Label)

private theorem labelled_exists (e : Equiv.Perm Label) :
    ∃ B : StandardImage V a, ∀ x y, Reduces V ((renamed e).chartGram a x y) (B.val x y) := by
  obtain ⟨B,_,_,h⟩ := physical_chart_three V (renamed e) a
  exact ⟨⟨B,renamed e,⟨e,renamed_equiv e⟩,fun x y => (h x y).1⟩,fun x y => (h x y).1⟩

private def labelled (e : Equiv.Perm Label) : StandardImage V a :=
  (labelled_exists V a e).choose

private theorem labelled_red (e : Equiv.Perm Label) (x y : Label) :
    Reduces V ((renamed e).chartGram a x y) ((labelled V a e).val x y) :=
  (labelled_exists V a e).choose_spec x y

private theorem labelled_surjective : Function.Surjective (labelled V a) := by
  rintro ⟨B,S,⟨e,h⟩,red⟩
  have eq : S.chartGram a = (renamed e).chartGram a :=
    (S.chart_eq_iff _ a).mpr (by simpa using h.trans (renamed_equiv e).symm)
  refine ⟨e,Subtype.ext (Matrix.ext fun x y => ?_)⟩
  have r := red x y
  rw [eq] at r
  exact (labelled_red V a e x y).unique r

theorem standard_image_finite : (StandardImage V a).Finite :=
  Finite.of_surjective (labelled V a) (labelled_surjective V a)

/-- The reference lift theorem prevents distinct complex charts
from merging after reduction. -/
private theorem labelled_eq (e f : Equiv.Perm Label) :
    labelled V a e = labelled V a f ↔ f * e⁻¹ ∈ standard.symmetryGroup := by
  constructor
  · intro same
    have r := labelled_red V a e
    rw [same] at r
    have m := reference_of_standard ⟨e,renamed_equiv e⟩ r
    have eq : (renamed e).chartGram a = (renamed f).chartGram a :=
      (reference_unique_lift m).unique ⟨(renamed e).chartGram_mem a,r⟩
        ⟨(renamed f).chartGram_mem a,labelled_red V a f⟩
    have h := ((renamed e).chart_eq_iff (renamed f) a).mp eq
    change standard.EquivalentVia standard (f * e⁻¹)
    simpa using (renamed_equiv e).symm.trans (h.trans (renamed_equiv f))
  · intro g
    have h : standard.EquivalentVia standard (f * e⁻¹) := g
    have eq : (renamed e).chartGram a = (renamed f).chartGram a := by
      apply ((renamed e).chart_eq_iff _ a).mpr
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using
        ((renamed_equiv e).trans h).trans (renamed_equiv f).symm
    apply Subtype.ext
    apply Matrix.ext
    intro x y
    have r := labelled_red V a e x y
    rw [eq] at r
    exact r.unique (labelled_red V a f x y)

/-- Choose a labelling for each matrix. All labellings of it are
obtained by composing on the left with a unique projective symmetry. -/
private def splitLabellings :
    Equiv.Perm Label ≃ StandardImage V a × standard.symmetryGroup := by
  choose r hr using labelled_surjective V a
  refine {
    toFun := fun e => (labelled V a e, ⟨e * (r (labelled V a e))⁻¹,
      (labelled_eq V a _ _).mp (hr _)⟩)
    invFun := fun b => b.2.val * r b.1
    left_inv := fun e => ?_
    right_inv := fun b => ?_ }
  · simp
  · obtain ⟨b,g⟩ := b
    have h : labelled V a (g.val * r b) = b := by
      refine Eq.trans ?_ (hr b)
      symm
      apply (labelled_eq V a _ _).mpr
      rw [mul_inv_cancel_right]
      exact g.property
    refine Prod.ext h (Subtype.ext ?_)
    change g.val * r b * (r (labelled V a (g.val * r b)))⁻¹ = g.val
    rw [h,mul_inv_cancel_right]

/-- At each place over three and for each fixed marked label the
physical standard orbit gives 16! / 48 distinct reduced charts. -/
theorem standard_image_card : Nat.card (StandardImage V a) = 435891456000 := by
  have h := Nat.card_congr (splitLabellings V a)
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    Nat.card_prod, standard_symmetry_order] at h
  have e : Nat.factorial 16 = 435891456000 * 48 := by decide
  omega

end Sic4.SIC
