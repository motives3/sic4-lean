import Sic4.ReplayGraphKeys
import Sic4.ReplayGraphStage

/-! Initial 1,088 graph records with checked child relabeling. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

#time theorem stageC : Range fixed 576 256 := verified_cached (by decide +kernel)

#time theorem stageD : Range fixed 832 256 := verified_cached (by decide +kernel)

theorem ready1088 : Ready fixed 1088 := (ready576.append stageC).append stageD

end Sic4.Anchor.Replay.GraphTrace
