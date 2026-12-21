import Sic4.AnchorLedger
import Sic4.AnchorRawTables
import Sic4.AnchorResidual0
import Sic4.AnchorResidual1
import Sic4.AnchorResidual2
import Sic4.AnchorResidual3
import Sic4.AnchorResidual4
import Sic4.AnchorResidual5
import Sic4.AnchorResidual6
import Sic4.AnchorResidual7
import Sic4.AnchorResidual8
import Sic4.AnchorResidual9
import Sic4.AnchorResidual10
import Sic4.AnchorResidual11

/-! All reference data for the real kernel corrections are fixed here.
The remaining tests concern elimination of graph sums and separation. -/
namespace Sic4.Anchor.Data

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

theorem tested (b : Fin 12) : Pivots.Defect b (rawTable b) ∧ Pivots.Null b (rawTable b) := by
  fin_cases b
  · exact Pivots.residual0
  · exact Pivots.residual1
  · exact Pivots.residual2
  · exact Pivots.residual3
  · exact Pivots.residual4
  · exact Pivots.residual5
  · exact Pivots.residual6
  · exact Pivots.residual7
  · exact Pivots.residual8
  · exact Pivots.residual9
  · exact Pivots.residual10
  · exact Pivots.residual11

noncomputable def kernels : Kernels :=
  Pivots.kernels rawTable ranks_checked rawTable_ok rawTable_packed
    (fun b => (tested b).1) (fun b => (tested b).2)

theorem via_checks (d : Reduction) (h : Comparisons) (S : SIC) : S.IsStandard :=
  classification (d.witness kernels h) S

end Sic4.Anchor.Data
