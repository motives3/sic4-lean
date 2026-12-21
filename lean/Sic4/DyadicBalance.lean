import Sic4.DyadicBinary
import Sic4.DyadicHalfData

/-! The three zero positions of a binary row in the divided seven-label block. -/
namespace Sic4.Dyadic

/-- If each of the first three rows reduces to zero on the near labels
and to a constant on the far labels, those three constants sum to zero. -/
theorem near_balance {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    [Field F] [CharP F 2] (φ : R →+* F)
    (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (G : Matrix (Fin 7) (Fin 7) R)
    (fact : ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V)
    (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2 * G i j * G j i = 2)
    (zero : ∀ i j : Fin 3, φ (G (near i) (near j)) = 0)
    (far : ∀ i : Fin 3, ∀ j : Fin 7, 3 ≤ j.val → φ (G (near i) j) = φ (G (near i) 3)) :
    (∑ i, φ (G (near i) 3)) = 0 := by
  classical
  by_cases h : ∀ i : Fin 3, φ (G (near i) 3) = 0
  · exact Finset.sum_eq_zero fun i _ => h i
  obtain ⟨i,nz⟩ := not_forall.mp h
  have small (j : Fin 7) (hj : j.val < 3) : φ (G (near i) j) = 0 :=
    zero i ⟨j.val,hj⟩
  have binary (j : Fin 7) :
      φ (G (near i) j) = 0 ∨ φ (G (near i) j) = φ (G (near i) 3) := by
    rcases lt_or_ge j.val 3 with hj|hj
    · exact Or.inl (small j hj)
    · exact Or.inr (far i j hj)
  have bal := binary_row_balance φ ker G fact diag opp (near i) 3 nz binary
  have terms (j : Fin 7) :
      (if φ (G (near i) j) = 0 then φ (G j 3) else 0) =
      (if j.val < 3 then φ (G j 3) else 0) := by
    by_cases hj : j.val < 3
    · rw [if_pos (small j hj), if_pos hj]
    · rw [far i j (le_of_not_gt hj), if_neg nz, if_neg hj]
  simp_rw [terms] at bal
  simpa [Fin.sum_univ_succ, near] using bal

end Sic4.Dyadic
