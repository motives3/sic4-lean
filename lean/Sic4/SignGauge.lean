import Sic4.SignRows
import Sic4.EdgePhaseProducts

/-! Dephasing identifies triangle phases with rescaled Gram entries.
The rank bound survives arbitrary field embeddings. -/

namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC)

theorem dephase_trianglePhase (a i j : Label) :
    S.trianglePhase a i j =
      (if i = j then 1 else (Real.sqrt 5 : ℂ)) * (S.dephaseAt a).signGram i j := by
  have tr : (S.dephaseAt a).triple a i j = S.triple a i j := by
    rw [triple_trace, triple_trace, dephase_projector, dephase_projector, dephase_projector]
  have he : (S.dephaseAt a).trianglePhase a i j = S.trianglePhase a i j := by
    apply (div_eq_one_iff_eq (S.trianglePhase_ne_zero a i j)).mp
    rw [trianglePhase_ratio, triangleRatio, tr]
    exact div_self (mul_ne_zero (mul_ne_zero (S.overlap_nonzero a i)
      (S.overlap_nonzero i j)) (S.overlap_nonzero j a))
  have row (k : Label) : (S.dephaseAt a).gramPhase a k = 1 := by
    by_cases h : k = a
    · rw [h, gramPhase_self]
    have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [gramPhase, if_neg (Ne.symm h), S.dephase_row a k h, ← mul_div_assoc, ← sq, hs]
    norm_num
  have col := (S.dephaseAt a).gramPhase_cancel a j
  rw [row, one_mul] at col
  rw [← he, trianglePhase, row, col, one_mul, mul_one]
  rfl

/-- Map both factors of the Gram matrix separately. An embedding need
not commute with complex conjugation. -/
theorem signGram_map_rank (σ : ℂ →+* ℂ) : (S.signGram.map σ).rank ≤ 4 := by
  let A : Matrix (Fin 4) Label ℂ := .of fun k i => S.v i k
  have h : S.signGram = Aᴴ * A := by ext i j; rfl
  rw [h, Matrix.map_mul]
  exact (rank_mul_le_right _ _).trans ((A.map σ).rank_le_card_height.trans_eq (Fintype.card_fin _))

end Sic4.SIC
