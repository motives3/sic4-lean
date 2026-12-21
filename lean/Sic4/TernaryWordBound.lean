import Sic4.TernaryMoments
import Sic4.TernaryEquations
import Sic4.TernaryOrbitWords

/-! A rank bound from a test for invariant word functionals at three.
The orbit sums are taken in characteristic zero before reduction. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail
open scoped Classical

variable (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Label)

/-- The test applies to linear functionals. We require no separation
of the different complex lifts by their individual reductions. -/
theorem pointed_word_bound {n : ℕ} (b : Fin n → List Letter)
    (test : ∀ g : List Letter → ResidueField V, WordEquations a g →
      (∀ e : RootPerm a, ∀ w, g (renameWord e.val w) = g w) →
      (∀ i, g (b i) = 0) → g = 0) :
    Nat.card (PointedChart a) ≤ n := by
  letI := pointed_finite a
  letI := Fintype.ofFinite (PointedChart a)
  let P := (id : PointedChart a → PointedChart a)
  let U := LinearMap.range (orbitWords P)
  have dim : Module.finrank ℂ U = Nat.card (PointedChart a) := by
    unfold U
    rw [LinearMap.finrank_range_of_inj (orbit_injective P Function.injective_id),
      Module.finrank_pi,Nat.card_eq_fintype_card]
  let X (d : PointedChart a × RootPerm a) := chartCopy (P d.1) d.2
  have integral (d : PointedChart a × RootPerm a) (l : Letter) :
      (X d).val l.1 l.2 ∈ V := by
    obtain ⟨_,_,_,red⟩ := chart_specialization_three V (X d).property
    exact (red l.1 l.2).1.mem
  rw [← dim]
  apply finrank_of_residue_test V U b
  · rintro _ ⟨c,rfl⟩ _
    exact word_maximum V (fun d : PointedChart a × RootPerm a => c d.1)
      (fun d (l : Letter) => (X d).val l.1 l.2) integral
  · rintro _ ⟨c,rfl⟩ g red zero
    refine test g (residue_equations X (fun d => c d.1) g red) ?_ zero
    intro e w
    have r := red (renameWord e.val w)
    rw [orbit_invariant] at r
    exact r.unique (red w)

theorem uniqueness_of_word_test (b : Fin 33 → List Letter)
    (test : ∀ g : List Letter → ResidueField V, WordEquations a g →
      (∀ e : RootPerm a, ∀ w, g (renameWord e.val w) = g w) →
      (∀ i, g (b i) = 0) → g = 0) (S : SIC) : S.IsStandard :=
  uniqueness_of_pointed_bound (pointed_word_bound V a b test) S

end Sic4.SIC
