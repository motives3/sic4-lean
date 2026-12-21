import Sic4.TernaryGap

/-! Counting with just the marked label retained. Two reference branches
and 32 distinct pointed charts would coexist in the presence of a
nonstandard system. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail

def keepMark (a : Label) : Setoid (shapeChart a) where
  r X Y := ∃ σ : Equiv.Perm Label, σ a = a ∧ X.val = Y.val.submatrix σ σ
  iseqv := by
    constructor
    · exact fun _ => ⟨1,rfl,rfl⟩
    · rintro X Y ⟨σ,ha,h⟩
      refine ⟨σ⁻¹,by rw [Equiv.Perm.inv_eq_iff_eq,ha],?_⟩
      rw [h]
      ext
      simp
    · rintro X Y Z ⟨σ,ha,h⟩ ⟨τ,hb,k⟩
      refine ⟨τ*σ,by rw [Equiv.Perm.mul_apply,ha,hb],?_⟩
      rw [h,k]
      rfl

abbrev PointedChart (a : Label) := Quotient (keepMark a)

theorem pointed_finite (a : Label) : Finite (PointedChart a) := by
  letI : Finite (shapeChart a) := (global_finiteness a).1
  exact Finite.of_surjective (Quotient.mk (keepMark a)) Quotient.mk_surjective

private def pointed (a : Label) (X : shapeChart a) := Quotient.mk (keepMark a) X

private theorem represents {a : Label} {X Y : shapeChart a} (S : SIC)
    (hy : Y.val = S.chartGram a) (eq : pointed a X = pointed a Y) :
    ∃ T : SIC, X.val = T.chartGram a ∧ (T.IsStandard ↔ S.IsStandard) := by
  obtain ⟨σ,fix,h⟩ := Quotient.exact eq
  let T : SIC :=
    ⟨fun i => S.v (σ i),fun i => S.unit _,fun i j ne => S.angle _ _ (σ.injective.ne ne)⟩
  have g : T.EquivalentVia S σ := (T.equivalentVia_iff_triple S σ a).mpr fun _ _ => rfl
  refine ⟨T,?_,?_⟩
  · rw [h,hy]
    ext i j
    simp only [Matrix.submatrix_apply,T,chartGram,Matrix.of_apply,fix]
  · constructor
    · rintro ⟨e,he⟩
      exact ⟨_,g.symm.trans he⟩
    · rintro ⟨e,he⟩
      exact ⟨_,g.trans he⟩

private theorem other_branch (a : Label) :
    ∃ X : shapeChart a, ∀ T : SIC, X.val ≠ T.chartGram a := by
  obtain ⟨V,h3,all⟩ := common_place_three
  letI := h3
  obtain ⟨B,_,_,red⟩ := all standard a
  have b : B ∈ StandardImage V a :=
    ⟨standard,⟨1,EquivalentVia.refl _⟩,fun i j => (red i j).1⟩
  obtain ⟨G,⟨hg,r⟩,_⟩ := reference_unique_lift (reference_cube (standard_reference b)).1
  refine ⟨⟨G,hg⟩,fun T eq => ?_⟩
  change G = T.chartGram a at eq
  rw [eq] at r
  exact cube_nonphysical b T r

theorem pointed_lower_of_nonstandard (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    34 ≤ Nat.card (PointedChart a) := by
  letI := pointed_finite a
  obtain ⟨f,nf,sep⟩ := asymmetric_marks a S ns
  let X : shapeChart a := ⟨standard.chartGram a,standard.chartGram_mem a⟩
  obtain ⟨Y,ny⟩ := other_branch a
  let p : Bool → PointedChart a := fun b => if b then pointed a X else pointed a Y
  have ne : pointed a Y ≠ pointed a X := by
    intro eq
    obtain ⟨T,t,_⟩ := represents standard rfl eq
    exact ny T t
  have ip : Function.Injective p := by
    intro b c e
    cases b <;> cases c
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  let q := pointed a ∘ f
  have iq : Function.Injective q := by
    intro u v e
    obtain ⟨σ,h,k⟩ := Quotient.exact e
    exact sep u v σ h k
  have dis (b : Bool) (u) : p b ≠ q u := by
    intro eq
    obtain ⟨T,nt,t⟩ := nf u
    cases b
    · obtain ⟨U,hu,_⟩ := represents (X := Y) (Y := f u) T t eq
      exact ny U hu
    · obtain ⟨U,hu,inc⟩ := represents (X := X) (Y := f u) T t eq
      have std : U.IsStandard :=
        ⟨1,(U.chart_eq_iff standard a).mp hu.symm⟩
      exact nt (inc.mp std)
  have bd := add_injections ip iq dis
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool,
    Nat.card_eq_fintype_card,Fintype.card_fin] at bd
  exact bd

theorem uniqueness_of_pointed_bound {a : Label} (bound : Nat.card (PointedChart a) ≤ 33)
    (S : SIC) : S.IsStandard := by
  by_contra ns
  have := pointed_lower_of_nonstandard a S ns
  omega

end Sic4.SIC
