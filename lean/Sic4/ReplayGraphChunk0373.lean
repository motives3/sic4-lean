import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 384321 through 385344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval384320 : Range fixed 384320 128 := verified_hot (by decide +kernel)
private theorem interval384448 : Range fixed 384448 128 := verified_hot (by decide +kernel)
private theorem interval384576 : Range fixed 384576 128 := verified_hot (by decide +kernel)
private theorem interval384704 : Range fixed 384704 128 := verified_hot (by decide +kernel)
private theorem interval384832 : Range fixed 384832 128 := verified_hot (by decide +kernel)
private theorem interval384960 : Range fixed 384960 128 := verified_hot (by decide +kernel)
private theorem interval385088 : Range fixed 385088 128 := verified_hot (by decide +kernel)
private theorem interval385216 : Range fixed 385216 128 := verified_hot (by decide +kernel)

theorem page373 : Range fixed 384320 1024 :=
  (((interval384320.append interval384448).append (interval384576.append interval384704)).append ((interval384832.append interval384960).append (interval385088.append interval385216)))

end Sic4.Anchor.Replay.GraphTrace
