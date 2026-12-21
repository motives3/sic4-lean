import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 766273 through 767296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval766272 : Range fixed 766272 128 := verified_hot (by decide +kernel)
private theorem interval766400 : Range fixed 766400 128 := verified_hot (by decide +kernel)
private theorem interval766528 : Range fixed 766528 128 := verified_hot (by decide +kernel)
private theorem interval766656 : Range fixed 766656 128 := verified_hot (by decide +kernel)
private theorem interval766784 : Range fixed 766784 128 := verified_hot (by decide +kernel)
private theorem interval766912 : Range fixed 766912 128 := verified_hot (by decide +kernel)
private theorem interval767040 : Range fixed 767040 128 := verified_hot (by decide +kernel)
private theorem interval767168 : Range fixed 767168 128 := verified_hot (by decide +kernel)

theorem page746 : Range fixed 766272 1024 :=
  (((interval766272.append interval766400).append (interval766528.append interval766656)).append ((interval766784.append interval766912).append (interval767040.append interval767168)))

end Sic4.Anchor.Replay.GraphTrace
