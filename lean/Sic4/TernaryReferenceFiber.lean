import Sic4.TernaryReal
import Sic4.TernaryModelLift

/-! Exact fibres at the reference matrices. The algebraic chart and
its physical subset have different images under reduction. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing Walsh FourierTail

variable {V : ValuationSubring ℂ} [CharP (ResidueField V) 3] {a : Label}
    {B : Matrix Label Label (ResidueField V)}

private theorem from_reference {t j : ResidueField V} {e : Equiv.Perm Label}
    (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1)
    (eq : ∀ x y, B x y = modelChart t j (e a) (e x) (e y)) (x y) : B x y ≠ 0 := by
  obtain ⟨_,_,n⟩ := all_reference_models V hj ht
  rw [eq,modelChart,Matrix.of_apply]
  exact div_ne_zero (mul_ne_zero (n _ _) (n _ _)) (n _ _)

/-- The full fibre in the complex chart has one member, without requiring
a Hermitian Gram. The mark and the ordering are fixed. -/
theorem reference_unique_lift (m : ReferenceChart a B) :
    ∃! G : Matrix Label Label ℂ,
      G ∈ shapeChart a ∧ ∀ x y, Reduces V (G x y) (B x y) := by
  have rig := (reference_test m).1
  obtain ⟨t,j,e,hj,ht,eq⟩ := m
  obtain ⟨z,w,_,_,_,_,charts⟩ := lift_model V hj ht
  obtain ⟨hm,red⟩ := charts (e a)
  let G := (modelChart z w (e a)).submatrix e e
  have g : G ∈ shapeChart a :=
    ⟨(Matrix.rank_submatrix_le e e _).trans hm.1,fun i => hm.2.1 (e i),
      fun i k ne => hm.2.2.1 _ _ (e.injective.ne ne),fun k => hm.2.2.2 _⟩
  have r (x y) : Reduces V (G x y) (B x y) := by
    rw [eq]
    exact red _ _
  exact ⟨G,⟨g,r⟩,fun _ h => lift_unique h.1 g h.2 r (from_reference hj ht eq) rig⟩

private theorem lift_sign {t z : ResidueField V} {u : ℂ}
    (p : Reduces V (Real.sqrt 5 : ℂ) z)
    (hu : Reduces V u t) (h : (u^2-2)^2=5) (s : t^2-2 = z) :
    u^2-2 = (Real.sqrt 5 : ℂ) := by
  have two : Reduces V 2 2 := by simpa using reduces_nat V 2
  have r := hu.sq.sub two
  rw [s] at r
  have sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans sq.symm) with eq|eq
  · exact eq
  · rw [eq] at r
    have d := r.add p
    rw [neg_add_cancel] at d
    have e := d.unique (show Reduces V 0 0 from ⟨0,rfl,map_zero _⟩)
    have g : (3:ResidueField V) = 0 := Cert.three_zero _
    have zero : z = 0 := by linear_combination -e + z*g
    have q := p.sq
    rw [sq,zero,zero_pow (by decide : 2 ≠ 0)] at q
    exact ((PoleReduction.Ground.five (V := V) ⟨.inr inferInstance⟩).out
      ((show Reduces V 5 5 by simpa using reduces_nat V 5).unique q)).elim

/-- The positive real square root determines precisely which of the
reference residues occur for complex lines, for every chosen relabelling. -/
theorem physical_lift_iff {t j : ResidueField V}
    (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1) (e : Equiv.Perm Label) (a : Label) :
    (∃ S : SIC, ∀ x y, Reduces V (S.chartGram a x y) (modelChart t j (e a) (e x) (e y))) ↔
      Reduces V (Real.sqrt 5 : ℂ) (t^2-2) := by
  constructor
  · rintro ⟨S,h⟩
    exact physical_sign hj ht h
  · intro p
    obtain ⟨z,w,tr,_,zr,wr,charts⟩ := lift_model V hj ht
    obtain ⟨T,eq⟩ := physical_model (lift_sign p tr zr rfl) wr
    let S : SIC := ⟨fun i => T.v (e i),fun i => T.unit _,fun i k ne => T.angle _ _ (e.injective.ne ne)⟩
    refine ⟨S,fun x y => ?_⟩
    have r := (charts (e a)).2 (e x) (e y)
    simpa only [chartGram,S,eq,modelChart,Matrix.of_apply] using r

end Sic4.SIC
