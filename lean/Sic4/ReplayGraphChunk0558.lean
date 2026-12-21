import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 573761 through 574784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval573760 : Range fixed 573760 128 := verified_hot (by decide +kernel)
private theorem interval573888 : Range fixed 573888 128 := verified_hot (by decide +kernel)
private theorem interval574016 : Range fixed 574016 128 := verified_hot (by decide +kernel)
private theorem interval574144 : Range fixed 574144 128 := verified_hot (by decide +kernel)
private theorem interval574272 : Range fixed 574272 128 := verified_hot (by decide +kernel)
private theorem interval574400 : Range fixed 574400 128 := verified_hot (by decide +kernel)
private theorem interval574528 : Range fixed 574528 128 := verified_hot (by decide +kernel)
private theorem interval574656 : Range fixed 574656 128 := verified_hot (by decide +kernel)

theorem page558 : Range fixed 573760 1024 :=
  (((interval573760.append interval573888).append (interval574016.append interval574144)).append ((interval574272.append interval574400).append (interval574528.append interval574656)))

end Sic4.Anchor.Replay.GraphTrace
