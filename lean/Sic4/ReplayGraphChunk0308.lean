import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 317761 through 318784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval317760 : Range fixed 317760 128 := verified_hot (by decide +kernel)
private theorem interval317888 : Range fixed 317888 128 := verified_hot (by decide +kernel)
private theorem interval318016 : Range fixed 318016 128 := verified_hot (by decide +kernel)
private theorem interval318144 : Range fixed 318144 128 := verified_hot (by decide +kernel)
private theorem interval318272 : Range fixed 318272 128 := verified_hot (by decide +kernel)
private theorem interval318400 : Range fixed 318400 128 := verified_hot (by decide +kernel)
private theorem interval318528 : Range fixed 318528 128 := verified_hot (by decide +kernel)
private theorem interval318656 : Range fixed 318656 128 := verified_hot (by decide +kernel)

theorem page308 : Range fixed 317760 1024 :=
  (((interval317760.append interval317888).append (interval318016.append interval318144)).append ((interval318272.append interval318400).append (interval318528.append interval318656)))

end Sic4.Anchor.Replay.GraphTrace
