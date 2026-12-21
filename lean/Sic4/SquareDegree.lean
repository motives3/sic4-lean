import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Degree bound for adjoining finitely many square roots. -/

namespace Sic4.SIC
open IntermediateField Polynomial

/-- Adjoining the elements in any order gives a tower with steps of degree
at most two. The square classes may be dependent. -/
theorem square_degree (F : Subfield ℂ) (s : Finset ℂ) (hs : ∀ z ∈ s, z ^ 2 ∈ F) :
    ∃ K : IntermediateField F ℂ, (∀ z ∈ s, z ∈ K) ∧ Module.Finite F K ∧
      Module.finrank F K ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by simp, inferInstance, ?_⟩
    rw [IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | @insert z s hz ih =>
    obtain ⟨K, mem, fin, bound⟩ := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    let c : K := algebraMap F K ⟨z ^ 2, hs z (Finset.mem_insert_self _ _)⟩
    have mon : (X ^ 2 - C c).Monic := monic_X_pow_sub_C _ (by decide)
    have root : aeval z (X ^ 2 - C c) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_self _
    have int : IsIntegral K z := ⟨_, mon, root⟩
    let L := IntermediateField.adjoin K ({z} : Set ℂ)
    have small : Module.finrank K L ≤ 2 := by
      rw [show Module.finrank K L = _ from IntermediateField.adjoin.finrank int]
      exact (natDegree_le_of_dvd (minpoly.dvd K z root) mon.ne_zero).trans_eq natDegree_X_pow_sub_C
    letI : Module.Finite K L := IntermediateField.adjoin.finiteDimensional int
    refine ⟨L.restrictScalars F, ?_, Module.Finite.trans K L, ?_⟩
    · intro w hw
      rw [mem_restrictScalars]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact mem_adjoin_simple_self _ _
      · exact L.algebraMap_mem ⟨w, mem w hw⟩
    · change Module.finrank F L ≤ _
      rw [← Module.finrank_mul_finrank F K L, Finset.card_insert_of_notMem hz, pow_succ]
      exact Nat.mul_le_mul bound small

end Sic4.SIC
