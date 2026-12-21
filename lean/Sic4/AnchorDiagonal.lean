import Sic4.AnchorDiagLeft
import Sic4.AnchorDiagTrunc
import Sic4.AnchorDiagDigits
import Sic4.AnchorKernels
import Sic4.AnchorErrorsSlotLedger

/-! The integer rows here refer to the exact reference compression.
Both remaining inputs are independent of the unknown sixteen lines. -/
namespace Sic4.Anchor.Data

open DiagDigits
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def DiagonalEntries : Prop :=
  ∀ b i a, |diagNumerator b i a -
    A (Diag.number ⟨b,i⟩) a * (4320*2^224)| ≤ 4320*2^223

theorem from_entries (h : DiagonalEntries) : DiagCondition :=
  diag_condition Diag.index measurement inverse (inverse_norm B_norm)
    (signed_sum A_total) (left_residual aRow_lt A_bound B_bound)
    (fun b i a => diag_trunc b i a _ (h b i a))

theorem via_diagonal (g : Slots.Reduction) (h : DiagonalEntries) (S : SIC) :
    S.IsStandard := by
  have eq := gram_of_diagonal kernels S (g.span S) (from_entries h)
  exact standard_of_grams S (eq 0) (eq 1)

theorem via_direct (g : Reduction) (h : DiagonalEntries) (S : SIC) :
    S.IsStandard := by
  have span := g.tape.span g.start g.indices g.raw rationalRows g.recipes g.valid g.check
      (Elim.moments g.dict S) (fun l => (g.minors l).vanish S)
      (tables S) (tables standard)
      (fun b i j => (identity S b i j).trans ((g.queries b i j).sound S))
  have eq := gram_of_diagonal kernels S span (from_entries h)
  exact standard_of_grams S (eq 0) (eq 1)

end Sic4.Anchor.Data
