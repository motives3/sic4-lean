import Sic4.AnchorInspect
import Sic4.AnchorRawTable11

namespace Sic4.Anchor.Pivots
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

theorem residual11 : Defect 11 Data.rawTable11 ∧ Null 11 Data.rawTable11 := by
  apply sufficient
  decide +kernel

end Sic4.Anchor.Pivots
