import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 445761 through 446784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval445760 : Range fixed 445760 128 := verified_hot (by decide +kernel)
private theorem interval445888 : Range fixed 445888 128 := verified_hot (by decide +kernel)
private theorem interval446016 : Range fixed 446016 128 := verified_hot (by decide +kernel)
private theorem interval446144 : Range fixed 446144 128 := verified_hot (by decide +kernel)
private theorem interval446272 : Range fixed 446272 128 := verified_hot (by decide +kernel)
private theorem interval446400 : Range fixed 446400 128 := verified_hot (by decide +kernel)
private theorem interval446528 : Range fixed 446528 128 := verified_hot (by decide +kernel)
private theorem interval446656 : Range fixed 446656 128 := verified_hot (by decide +kernel)

theorem page433 : Range fixed 445760 1024 :=
  (((interval445760.append interval445888).append (interval446016.append interval446144)).append ((interval446272.append interval446400).append (interval446528.append interval446656)))

end Sic4.Anchor.Replay.GraphTrace
