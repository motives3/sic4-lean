import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 361793 through 362816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval361792 : Range fixed 361792 128 := verified_hot (by decide +kernel)
private theorem interval361920 : Range fixed 361920 128 := verified_hot (by decide +kernel)
private theorem interval362048 : Range fixed 362048 128 := verified_hot (by decide +kernel)
private theorem interval362176 : Range fixed 362176 128 := verified_hot (by decide +kernel)
private theorem interval362304 : Range fixed 362304 128 := verified_hot (by decide +kernel)
private theorem interval362432 : Range fixed 362432 128 := verified_hot (by decide +kernel)
private theorem interval362560 : Range fixed 362560 128 := verified_hot (by decide +kernel)
private theorem interval362688 : Range fixed 362688 128 := verified_hot (by decide +kernel)

theorem page351 : Range fixed 361792 1024 :=
  (((interval361792.append interval361920).append (interval362048.append interval362176)).append ((interval362304.append interval362432).append (interval362560.append interval362688)))

end Sic4.Anchor.Replay.GraphTrace
