import Sic4.AnchorInspect

/-! Local residual bounds can be checked in separate kernel invocations.
The shared column data are accepted only after exact comparison with
the reference matrix and the proposed preconditioner. -/
namespace Sic4.Anchor.Columns

open Finset Correction
set_option exponentiation.threshold 800
set_option maxHeartbeats 1500000

variable {m n r : ℕ}

theorem chunk (f : Fin m → ℤ) (b : ℤ) (hn : 0 ≤ b)
    (test : ∀ i, (m:ℤ)*f i ≤ b) : sumZ f ≤ b := by
  by_cases hm : m = 0
  · subst m
    simp only [sumZ_eq,Finset.univ_eq_empty,Finset.sum_empty]
    exact hn
  have pos : 0 < (m:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have t := sum_le_sum (s := univ) (fun i _ => test i)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  exact (sumZ_eq _).trans_le ((mul_le_mul_iff_right₀ pos).mp t)

theorem certify (b : Fin 12) (A : Pivots.Table b) (p : Fin (Data.size b) → Column)
    (test : ∀ i, p i = Pivots.first b A i)
    (small : ∀ i, (Pivots.rank b:ℤ) *
      norm (Pivots.rank b) (leftCols (Pivots.checked b).pivot p i) ≤ 2^444)
    (tiny : ∀ j, (Pivots.extra b:ℤ) *
      norm (Pivots.rank b) (rightCols (Pivots.Y b) p j) ≤ 2^474) :
    Pivots.Defect b A ∧ Pivots.Null b A :=
  ⟨defect_of_test _ _ _ p test (chunk _ _ (by norm_num) small),
    null_of_test _ _ _ p test (chunk _ _ (by norm_num) tiny)⟩

end Sic4.Anchor.Columns
