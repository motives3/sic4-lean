import Sic4.TernaryBlocks
import Sic4.TernarySymmetry
import Sic4.TernaryCert

/-! The reference grid and the moving anchor. -/
noncomputable section
namespace Sic4.Walsh
open Finset Matrix IsLocalRing FourierTail SIC

variable {F : Type} [Field F] {i : F} {A : Matrix Label Label F}

def Grid (A : Matrix Label Label F) : Prop :=
  ∀ x u t : Site, pathRatio A (weylLabel x) (weylLabel (x+u)) (weylLabel (x+t)) =
    pathRatio A 0 (weylLabel u) (weylLabel t)

theorem Grid.shift (g : Grid A) (a x y z : Site) :
    pathRatio A (weylLabel (a+x)) (weylLabel (a+y)) (weylLabel (a+z)) =
      pathRatio A (weylLabel x) (weylLabel y) (weylLabel z) := by
  have p := g (a+x) (y-x) (z-x)
  rwa [show a+x+(y-x) = a+y by abel,show a+x+(z-x) = a+z by abel,
    ← g x,add_sub_cancel,add_sub_cancel] at p

theorem Grid.transpose (g : Grid A) : Grid Aᵀ := by
  intro x u t
  rw [pathRatio_transpose,pathRatio_transpose]
  simpa only [add_zero,show weylLabel 0 = 0 by rfl] using g.shift x t u 0

theorem Grid.symmetric (g : Grid A) : PreservesPaths A switch := by
  intro x z y
  obtain ⟨a,rfl⟩ := weylLabel_bijective.surjective x
  obtain ⟨b,rfl⟩ := weylLabel_bijective.surjective z
  obtain ⟨c,rfl⟩ := weylLabel_bijective.surjective y
  have s (p : Site) : weylLabel ((1,0) + p) = switch (weylLabel p) := by
    rw [weylLabel_add]
    rfl
  simpa only [s] using (g.shift (1,0) a b c).symm

variable [CharP F 3]

theorem grid_rigid (hi : i ^ 2 = -1) (g : Grid A)
    (weight : ∀ x y, ∑ z, pathRatio A x z y = 1)
    (test : BlockInjective i (fun u t => pathRatio A 0 (weylLabel u) (weylLabel t))) :
    PathRigid A := by
  let e := Equiv.ofBijective weylLabel weylLabel_bijective
  have w (t : Site) : ∑ u, pathRatio A 0 (weylLabel u) (weylLabel t) = 1 :=
    (Equiv.sum_comp e (fun z => pathRatio A 0 z (weylLabel t))).trans (weight 0 _)
  intro h skew hp x z y
  let H (u v : Site) := h (weylLabel u) (weylLabel v)
  have p (a t : Site) :
      ∑ u, pathRatio A 0 (weylLabel u) (weylLabel t) *
        (H a (a+u) + H (a+u) (a+t) - H a (a+t)) = 0 := by
    let l := weylLabel a
    let r := weylLabel (a+t)
    refine Eq.trans ?_ (hp l r)
    refine Fintype.sum_equiv ((Equiv.addLeft a).trans e) _ _ ?_
    intro u
    rw [← g a]
    rfl
  obtain ⟨a,rfl⟩ := weylLabel_bijective.surjective x
  obtain ⟨b,rfl⟩ := weylLabel_bijective.surjective z
  obtain ⟨c,rfl⟩ := weylLabel_bijective.surjective y
  exact block_rigidity hi test w H (fun _ _ => skew _ _) p a b c

/-- The residue of the imaginary unit may equal either square root
of minus one. The second sign transposes the raw matrix. -/
theorem model_rigid {t j : F} (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1)
    (g : Grid (modelGram t j))
    (weight : ∀ x y, ∑ z, pathRatio (modelGram t j) x z y = 1) :
    PathRigid (modelGram t j) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hj.symm) with eq|eq
  · have e : t^2 = 2+j := by linear_combination eq
    exact grid_rigid hj g weight (ternary_cert hj e)
  · have e : t^2 = 2 + (-j) := by linear_combination eq
    have neg : (-j)^2 = -1 := by rw [neg_sq,hj]
    have tr : modelGram t (-j) = (modelGram t j)ᵀ := Matrix.ext (modelGram_neg t j)
    have test : PathRigid (modelGram t (-j)) := by
      apply grid_rigid neg _ _ (ternary_cert neg e)
      · rw [tr]
        exact g.transpose
      · intro x y
        simp only [tr,pathRatio_transpose,weight]
    rw [tr] at test
    exact test.transpose

variable {V : ValuationSubring ℂ} [CharP (ResidueField V) 3]

theorem reference_grid {t j : ResidueField V}
    (chart : ∀ a x y, Reduces V (standard.chartGram a x y) (modelChart t j a x y)) :
    Grid (modelGram t j) ∧ ∀ x y, ∑ z, pathRatio (modelGram t j) x z y = 1 := by
  refine ⟨modelChart_covariant chart,fun x y => ?_⟩
  have sq := residue_square (standard.chartGram_mem x) (chart x) x y
  have one (u) : modelChart t j x x u = 1 := by
    have r := chart x x u
    rw [(standard.chartGram_mem x).2.2.2] at r
    exact r.unique ⟨1,rfl,map_one _⟩
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  have four : (4 : ResidueField V) = 1 := by linear_combination h3
  simp only [one,one_mul,mul_one,four] at sq
  exact sq

end Sic4.Walsh
