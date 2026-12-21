import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 61761 through 62784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval61760 : Range fixed 61760 128 := verified_hot (by decide +kernel)
private theorem interval61888 : Range fixed 61888 128 := verified_hot (by decide +kernel)
private theorem interval62016 : Range fixed 62016 128 := verified_hot (by decide +kernel)
private theorem interval62144 : Range fixed 62144 128 := verified_hot (by decide +kernel)
private theorem interval62272 : Range fixed 62272 128 := verified_hot (by decide +kernel)
private theorem interval62400 : Range fixed 62400 128 := verified_hot (by decide +kernel)
private theorem interval62528 : Range fixed 62528 128 := verified_hot (by decide +kernel)
private theorem interval62656 : Range fixed 62656 128 := verified_hot (by decide +kernel)

theorem page58 : Range fixed 61760 1024 :=
  (((interval61760.append interval61888).append (interval62016.append interval62144)).append ((interval62272.append interval62400).append (interval62528.append interval62656)))

end Sic4.Anchor.Replay.GraphTrace
