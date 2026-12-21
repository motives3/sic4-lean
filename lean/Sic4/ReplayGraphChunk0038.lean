import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 41281 through 42304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval41280 : Range fixed 41280 128 := verified_hot (by decide +kernel)
private theorem interval41408 : Range fixed 41408 128 := verified_hot (by decide +kernel)
private theorem interval41536 : Range fixed 41536 128 := verified_hot (by decide +kernel)
private theorem interval41664 : Range fixed 41664 128 := verified_hot (by decide +kernel)
private theorem interval41792 : Range fixed 41792 128 := verified_hot (by decide +kernel)
private theorem interval41920 : Range fixed 41920 128 := verified_hot (by decide +kernel)
private theorem interval42048 : Range fixed 42048 128 := verified_hot (by decide +kernel)
private theorem interval42176 : Range fixed 42176 128 := verified_hot (by decide +kernel)

theorem page38 : Range fixed 41280 1024 :=
  (((interval41280.append interval41408).append (interval41536.append interval41664)).append ((interval41792.append interval41920).append (interval42048.append interval42176)))

end Sic4.Anchor.Replay.GraphTrace
