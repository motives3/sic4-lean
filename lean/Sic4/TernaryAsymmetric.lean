import Sic4.AntiClassification
import Sic4.ShapeFiniteness

/-! A nonstandard configuration would contribute two disjoint free
labelling orbits, even before one studies reduction at any place. -/

noncomputable section
namespace Sic4.SIC

variable (S : SIC)

private def side (b : Bool) : SIC := if b then S.conjugateFrame else S

private theorem side_nonstandard (ns : ¬ S.IsStandard) (b : Bool) :
    ¬ (side S b).IsStandard := by
  cases b
  · exact ns
  change ¬ S.conjugateFrame.IsStandard
  intro h
  obtain ⟨f,inj,real⟩ := S.conjugateFrame.standard_iff_real.mp h
  refine ns (S.standard_iff_real.mpr ⟨f,inj,fun i j => ?_⟩)
  simpa only [conjugateFrame_triple,Complex.star_def,Complex.conj_im,neg_eq_zero]
    using real i j

private theorem side_eq (ns : ¬ S.IsStandard) (b c : Bool) (σ : Equiv.Perm Label)
    (h : (side S b).EquivalentVia (side S c) σ) : b = c := by
  have separate (e : Equiv.Perm Label) : ¬ S.conjugateFrame.EquivalentVia S e := by
    intro g
    obtain ⟨U,hu⟩ := g
    exact ns (S.standard_iff_anti.mpr ⟨U,e,hu⟩)
  cases b <;> cases c
  · rfl
  · exact (separate _ h.symm).elim
  · exact (separate _ h).elim
  · rfl

private def copyAt (b : Bool) (e : Equiv.Perm Label) : SIC where
  v x := (side S b).v (e x)
  unit x := (side S b).unit (e x)
  angle x y h := (side S b).angle (e x) (e y) (e.injective.ne h)

private theorem copy_equiv (b : Bool) (e : Equiv.Perm Label) :
    (copyAt S b e).EquivalentVia (side S b) e := by
  apply ((copyAt S b e).equivalentVia_iff_triple _ e 0).mpr
  intro i j
  rfl

private theorem copy_nonstandard (ns : ¬ S.IsStandard) (b : Bool) (e : Equiv.Perm Label) :
    ¬ (copyAt S b e).IsStandard := by
  rintro ⟨σ,g⟩
  exact side_nonstandard S ns b ⟨_,(copy_equiv S b e).symm.trans g⟩

def copyChart (a : Label) (u : Bool × Equiv.Perm Label) : shapeChart a :=
  ⟨(copyAt S u.1 u.2).chartGram a, (copyAt S u.1 u.2).chartGram_mem a⟩

theorem copy_injective (a : Label) (ns : ¬ S.IsStandard) :
    Function.Injective (copyChart S a) := by
  rintro ⟨b,e⟩ ⟨c,f⟩ eq
  have k := ((copyAt S b e).chart_eq_iff (copyAt S c f) a).mp (congrArg Subtype.val eq)
  have h : (side S b).EquivalentVia (side S c) (f * e⁻¹) := by
    simpa using (copy_equiv S b e).symm.trans (k.trans (copy_equiv S c f))
  have same := side_eq S ns b c _ h
  subst c
  have id : f * e⁻¹ = 1 := by
    by_contra hn
    exact side_nonstandard S ns b ((side S b).standard_of_symmetry _ h hn)
  exact Prod.ext rfl (mul_inv_eq_one.mp id).symm

/-- Each permutation of either orientation produces its own complex chart. -/
theorem asymmetric_orbits (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ f : Bool × Equiv.Perm Label → shapeChart a, Function.Injective f ∧
      ∀ u, ∃ T : SIC, ¬ T.IsStandard ∧ (f u).val = T.chartGram a :=
  ⟨copyChart S a, copy_injective S a ns,fun u =>
    ⟨_,copy_nonstandard S ns u.1 u.2,rfl⟩⟩

theorem nonstandard_chart_ne {S T : SIC} (a : Label)
    (ns : ¬ S.IsStandard) (std : T.IsStandard) : S.chartGram a ≠ T.chartGram a := by
  intro eq
  obtain ⟨e,h⟩ := std
  exact ns ⟨_,((S.chart_eq_iff T a).mp eq).trans h⟩

/-- Fixing the anchor and forgetting the order of the other fifteen
labels still leaves sixteen distinct marks in each orientation. -/
theorem asymmetric_marks (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ f : Bool × Label → shapeChart a,
      (∀ u, ∃ T : SIC, ¬ T.IsStandard ∧ (f u).val = T.chartGram a) ∧
      ∀ u v (σ : Equiv.Perm Label), σ a = a →
        (f u).val = (f v).val.submatrix σ σ → u = v := by
  refine ⟨fun u => copyChart S a (u.1,Equiv.swap a u.2),
    fun u => ⟨_,copy_nonstandard S ns u.1 (Equiv.swap a u.2),rfl⟩,?_⟩
  rintro ⟨b,x⟩ ⟨c,y⟩ σ fix eq
  have h : copyChart S a (b,Equiv.swap a x) = copyChart S a (c,Equiv.swap a y * σ) := by
    apply Subtype.ext
    refine eq.trans ?_
    apply Matrix.ext
    intro i j
    simp only [copyChart,copyAt,chartGram,Matrix.submatrix_apply,Matrix.of_apply,
      Equiv.Perm.mul_apply,fix]
  have same := copy_injective S a ns h
  have bc : b = c := congrArg Prod.fst same
  refine Prod.ext bc ?_
  have e := congrArg (fun p : Bool × Equiv.Perm Label => p.2 a) same
  simpa only [Equiv.Perm.mul_apply,fix,Equiv.swap_apply_left] using e

end Sic4.SIC
