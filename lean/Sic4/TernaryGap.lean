import Sic4.TernarySeparation
import Sic4.TernaryAsymmetric
import Sic4.GlobalFiniteness

/-! A gap in the possible cardinalities of the unrestricted complex chart.
The two asymmetric labelling orbits are counted before reduction. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail

variable {a : Label}

/-- The two reference branches lift injectively and their union meets no
nonstandard physical chart. -/
theorem reference_injection (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Label) :
    ∃ f : {B : Matrix Label Label (ResidueField V) // ReferenceChart a B} → shapeChart a,
      Function.Injective f ∧ (∀ b i j, Reduces V ((f b).val i j) (b.val i j)) ∧
      ∀ b (S : SIC), ¬ S.IsStandard → (f b).val ≠ S.chartGram a := by
  let R := {B : Matrix Label Label (ResidueField V) // ReferenceChart a B}
  have ex (b : R) : ∃ G : shapeChart a, ∀ i j, Reduces V (G.val i j) (b.val i j) := by
    obtain ⟨G,⟨hg,h⟩,_⟩ := reference_unique_lift b.property
    exact ⟨⟨G,hg⟩,h⟩
  choose f hf using ex
  refine ⟨f,?_,hf,?_⟩
  · intro b c eq
    apply Subtype.ext
    ext x y
    have r := hf b x y
    rw [eq] at r
    exact r.unique (hf c x y)
  · intro b S ns same
    have r := hf b
    rw [same] at r
    exact ns ((standard_iff_reference r).mpr b.property)

theorem add_injections {X Y Z : Type} [Finite Z] {f : X → Z} {g : Y → Z}
    (i : Function.Injective f) (j : Function.Injective g) (d : ∀ x y, f x ≠ g y) :
    Nat.card X + Nat.card Y ≤ Nat.card Z := by
  have inj : Function.Injective (Sum.elim f g) := by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (i eq)
    · exact (d x y eq).elim
    · exact (d y x eq.symm).elim
    · exact congrArg Sum.inr (j eq)
  letI : Finite X := Finite.of_injective f i
  letI : Finite Y := Finite.of_injective g j
  rw [← Nat.card_sum]
  exact Nat.card_le_card_of_injective _ inj

theorem chart_lower (a : Label) : 871782912000 ≤ Nat.card (shapeChart a) := by
  letI : Finite (shapeChart a) := (global_finiteness a).1
  obtain ⟨V,h3,_⟩ := common_place_three
  letI := h3
  obtain ⟨f,inj,_⟩ := reference_injection V a
  rw [← reference_card V a]
  exact Nat.card_le_card_of_injective _ inj

theorem chart_lower_of_nonstandard (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    42717362688000 ≤ Nat.card (shapeChart a) := by
  letI : Finite (shapeChart a) := (global_finiteness a).1
  obtain ⟨V,h3,_⟩ := common_place_three
  letI := h3
  obtain ⟨f,inj,_,sep⟩ := reference_injection V a
  obtain ⟨g,j,hg⟩ := asymmetric_orbits a S ns
  have d (x y) : f x ≠ g y := by
    obtain ⟨T,nt,e⟩ := hg y
    exact fun q => sep x T nt ((congrArg Subtype.val q).trans e)
  have bd := add_injections inj j d
  rw [reference_card,Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool,
    Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at bd
  exact bd

/-- An upper bound for the complex matrix problem would decide
uniqueness even if it allowed many nonphysical isolated points. -/
theorem uniqueness_of_chart_bound {a : Label} (bound : Nat.card (shapeChart a) < 42717362688000)
    (S : SIC) : S.IsStandard :=
  Classical.byContradiction fun ns => (not_le.mpr bound) (chart_lower_of_nonstandard a S ns)

end Sic4.SIC
