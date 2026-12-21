import Sic4.TernaryBoundaryWindow
import Sic4.TernaryStarTarget
import Sic4.TernaryStarVanish

/-! Exact obstruction to using the first sparse window as a certificate. -/
noncomputable section
namespace Sic4.SIC
open Finset

/-- The minimal-support condition holds for the whole functional. -/
theorem boundary_dead (A : Finset Label) (sub : A ⊂ starLabels) (ha : (0:Label) ∈ A)
    (w : List Letter) (onA : LivesOn A w) : boundary 0 starWord w = 0 := by
  by_contra nz
  apply sub.2
  apply star_minimal A ha
  intro e he
  rcases boundary_support 0 starWord w nz with h|h
  · exact onA e (h.mem_iff.mpr he)
  · have d := onA _ (h.mem_iff.mpr (List.mem_map_of_mem he))
    unfold reverseLetter at d
    split at d
    · exact d
    · exact ⟨d.2,d.1⟩

/-- At D = 2661 the original local test has a nonzero target
that does not extend to an odd functional, independently of any SIC. -/
theorem first_window_gap :
    ∃ (A : Finset Label) (f : Window 2661 → ZMod 3),
      WindowEquations 0 2661 f ∧
      (∀ B ⊂ A, (0:Label) ∈ B → ∀ u : Window 2661, LivesOn B u.val → f u = 0) ∧
      (∃ w : Window 2661, LocalTarget 0 A w.val ∧ f w = 1) ∧
      ¬ ∃ g : List Letter → ZMod 3, OddMoments 0 g ∧ ∀ u : Window 2661, g u.val = f u := by
  let f (w : Window 2661) := boundary 0 starWord w.val
  let w : Window 2661 := ⟨starWord,star_length.le⟩
  have one : f w = 1 := boundary_one 0 1 (by decide) starWord
    (by rw [star_length]; decide) star_mem
  refine ⟨starLabels,f,boundary_window 0 1 (by decide) starWord star_mem
      2661 star_length (by decide),fun B sub ha u hu => boundary_dead B sub ha _ hu,
    ⟨w,star_target,one⟩,?_⟩
  rintro ⟨g,hg,ext⟩
  have z : g w.val = 0 := hg.star_vanish starWord 1 (by decide) star_mem
  exact zero_ne_one (z.symm.trans ((ext w).trans one))

/-- The hypothesis of uniqueness_of_local_window at its minimum
cutoff is false. The sufficient implication itself remains valid. -/
theorem first_local_test_fails :
    ¬ (∀ (A : Finset Label) (f : Window 2661 → ZMod 3), WindowEquations 0 2661 f →
      (∀ B ⊂ A, (0:Label) ∈ B → ∀ u : Window 2661, LivesOn B u.val → f u = 0) →
      ∀ w : Window 2661, LocalTarget 0 A w.val → f w = 0) := by
  obtain ⟨A,f,h,z,⟨w,hw,one⟩,_⟩ := first_window_gap
  exact fun test => one_ne_zero (one.symm.trans (test A f h z w hw))

end Sic4.SIC
