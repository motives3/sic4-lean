import Sic4.AnchorMeasureCheck
import Sic4.AnchorMeasureLookup
import Sic4.AnchorMeasureSym0
import Sic4.AnchorMeasureSym1
import Sic4.AnchorMeasureSym2
import Sic4.AnchorMeasureSym3

/-! The reference data, caches and selector symmetry are fixed.
One signed mask comparison remains per measured kernel column. -/
namespace Sic4.Anchor.Measure
open Data
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

theorem symmetric (b : Fin 12) (r s : Fin (size b)) : request b r s = request b s r := by
  revert r s
  fin_cases b
  · exact sorted0
  · exact sorted1
  · exact sorted2
  · exact sorted3
  · exact sorted4
  · exact sorted5
  · exact sorted6
  · exact sorted7
  · exact sorted8
  · exact sorted9
  · exact sorted10
  · exact sorted11

theorem unpack (h : ∀ b i, checked lookup b i) : DiagonalEntries :=
  fun b i => packed_check lookup lookup_ok b i (symmetric b) (h b i)

theorem classify (g : Slots.Reduction) (h : ∀ b i, checked lookup b i) (S : SIC) :
    S.IsStandard :=
  via_diagonal g (unpack h) S

end Sic4.Anchor.Measure
