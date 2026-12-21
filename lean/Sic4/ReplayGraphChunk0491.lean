import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 505153 through 506176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval505152 : Range fixed 505152 128 := verified_hot (by decide +kernel)
private theorem interval505280 : Range fixed 505280 128 := verified_hot (by decide +kernel)
private theorem interval505408 : Range fixed 505408 128 := verified_hot (by decide +kernel)
private theorem interval505536 : Range fixed 505536 128 := verified_hot (by decide +kernel)
private theorem interval505664 : Range fixed 505664 128 := verified_hot (by decide +kernel)
private theorem interval505792 : Range fixed 505792 128 := verified_hot (by decide +kernel)
private theorem interval505920 : Range fixed 505920 128 := verified_hot (by decide +kernel)
private theorem interval506048 : Range fixed 506048 128 := verified_hot (by decide +kernel)

theorem page491 : Range fixed 505152 1024 :=
  (((interval505152.append interval505280).append (interval505408.append interval505536)).append ((interval505664.append interval505792).append (interval505920.append interval506048)))

end Sic4.Anchor.Replay.GraphTrace
