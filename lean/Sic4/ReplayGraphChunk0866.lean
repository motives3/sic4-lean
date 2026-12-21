import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 889153 through 890176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval889152 : Range fixed 889152 128 := verified_hot (by decide +kernel)
private theorem interval889280 : Range fixed 889280 128 := verified_hot (by decide +kernel)
private theorem interval889408 : Range fixed 889408 128 := verified_hot (by decide +kernel)
private theorem interval889536 : Range fixed 889536 128 := verified_hot (by decide +kernel)
private theorem interval889664 : Range fixed 889664 128 := verified_hot (by decide +kernel)
private theorem interval889792 : Range fixed 889792 128 := verified_hot (by decide +kernel)
private theorem interval889920 : Range fixed 889920 128 := verified_hot (by decide +kernel)
private theorem interval890048 : Range fixed 890048 128 := verified_hot (by decide +kernel)

theorem page866 : Range fixed 889152 1024 :=
  (((interval889152.append interval889280).append (interval889408.append interval889536)).append ((interval889664.append interval889792).append (interval889920.append interval890048)))

end Sic4.Anchor.Replay.GraphTrace
