import Sic4.TernaryModelLiftShape
import Sic4.TernaryRecognition

/-! Every prescribed pair of reference residues lifts at the same place.
An algebraic chart does not require the two factors to be Hermitian duals. -/
noncomputable section
namespace Sic4.Walsh
open Complex IsLocalRing FourierTail

private theorem matching_root {V : ValuationSubring ℂ} {z : ℂ} {t : ResidueField V}
    (h : Reduces V (z^2) (t^2)) : ∃ w : ℂ, Reduces V w t ∧ w^2=z^2 := by
  have m : z ∈ V := by
    rcases eq_or_ne z 0 with e|e
    · exact e.symm ▸ V.zero_mem
    rcases V.mem_or_inv_mem z with j|j
    · exact j
    have k := V.mul_mem _ _ h.mem j
    rwa [sq,mul_inv_cancel_right₀ e] at k
  obtain ⟨b,hb⟩ := red_of_mem m
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hb.sq.unique h) with e|e
  · exact ⟨z,e ▸ hb,rfl⟩
  · have neg : Reduces V (-z) (-b) := by
      obtain ⟨y,rfl,rfl⟩ := hb
      exact ⟨-y,rfl,map_neg _ _⟩
    rw [e,neg_neg] at neg
    exact ⟨-z,neg,neg_sq z⟩

private theorem root_of_shift {q : ℂ} (h : q^2=5) : ∃ z : ℂ, z^2=2+q := by
  have s : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have a : (amplitude : ℂ)^2 = 2 + (Real.sqrt 5 : ℂ) := by exact_mod_cast amplitude_eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans s.symm) with eq|eq
  · exact ⟨_,eq.symm ▸ a⟩
  · refine ⟨I / (amplitude : ℂ),?_⟩
    have n : 2 + (Real.sqrt 5 : ℂ) ≠ 0 := by
      intro z
      have m : (Real.sqrt 5 : ℂ) = -2 := by linear_combination z
      rw [m] at s
      norm_num at s
    rw [div_pow,I_sq,a,div_eq_iff n,eq]
    linear_combination s

variable (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]

theorem lift_model {t j : ResidueField V} (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1) :
    ∃ z w : ℂ, Reduces V z t ∧ Reduces V w j ∧ (z^2-2)^2=5 ∧ w^2= -1 ∧
      ∀ a, modelChart z w a ∈ SIC.shapeChart a ∧
        ∀ x y, Reduces V (modelChart z w a x y) (modelChart t j a x y) := by
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  have h5 : Reduces V 5 5 := by simpa using reduces_nat V 5
  have two : Reduces V 2 2 := by simpa using reduces_nat V 2
  have sq5 : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  obtain ⟨q,rq,q2⟩ := matching_root (show Reduces V ((Real.sqrt 5 : ℂ)^2) ((t^2-2)^2) by
    rw [sq5,ht,show (-1 : ResidueField V) = 5 by linear_combination -2 * h3]
    exact h5)
  rw [sq5] at q2
  obtain ⟨b,hb⟩ := root_of_shift q2
  obtain ⟨z,rz,z2⟩ := matching_root (show Reduces V (b^2) (t^2) by
    rw [hb]
    simpa only [show 2 + (t^2-2) = t^2 by ring] using two.add rq)
  have hz : (z^2 - 2)^2=5 := by rw [z2,hb,add_sub_cancel_left,q2]
  obtain ⟨w,rw',w2⟩ := matching_root (show Reduces V (I^2) (j^2) by
    rw [hj,I_sq]
    exact ⟨-1, by simp, by simp⟩)
  rw [I_sq] at w2
  obtain ⟨_,_,nz⟩ := all_reference_models V hj ht
  have n : t^2+3 ≠ 0 := by
    intro e
    have g : t^2-2 = 1 := by linear_combination e - 2 * h3
    rw [g,one_pow] at ht
    have absurd : (1 : ResidueField V) = 0 := by linear_combination h3 - ht
    exact one_ne_zero absurd
  have red := reduce_modelGram rz rw' n
  refine ⟨z,w,rz,rw',hz,w2,fun a => ⟨modelChart_mem hz w2 a,fun x y => ?_⟩⟩
  exact ((red a x).mul (red x y)).div (red a y) (nz a y)

end Sic4.Walsh
