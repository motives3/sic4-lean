import Sic4.AnchorScaleChecks
import Batteries.Tactic.OpenPrivate

/-! Block-specific bounds from the exact integer row totals. -/
namespace Sic4.Anchor.Data

open private e_0_242 e_1_222 e_2_176 e_3_156 e_4_121 e_5_84 e_6_99 e_7_79 e_8_58 e_9_68 e_10_51 e_11_44 from Sic4.AnchorScaleChecks

def specificBound : Fin 12 → ℕ := ![341,116,31,109,23,7,32,22,7,18,8,8]

theorem table_specific (b : Fin 12) :
    sumRows b (size b) ≤ specificBound b ^ 2 * 4320^2 * 2^192 := by
  fin_cases b
  · exact e_0_242.trans_le (by decide +kernel)
  · exact e_1_222.trans_le (by decide +kernel)
  · exact e_2_176.trans_le (by decide +kernel)
  · exact e_3_156.trans_le (by decide +kernel)
  · exact e_4_121.trans_le (by decide +kernel)
  · exact e_5_84.trans_le (by decide +kernel)
  · exact e_6_99.trans_le (by decide +kernel)
  · exact e_7_79.trans_le (by decide +kernel)
  · exact e_8_58.trans_le (by decide +kernel)
  · exact e_9_68.trans_le (by decide +kernel)
  · exact e_10_51.trans_le (by decide +kernel)
  · exact e_11_44.trans_le (by decide +kernel)

theorem row_group_bound (h : ∀ t : Fin 16384, scaleValue t ≤ (v t.val : ℤ))
    (b : Fin 12) :
    (∑ i, ∑ j, scaleTerm b i j) ≤ (specificBound b : ℤ)^2 * 4320^2 * 2^192 :=
  (sumRows_bound h b).trans (by exact_mod_cast table_specific b)

end Sic4.Anchor.Data
