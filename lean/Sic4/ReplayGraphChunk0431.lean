import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 443713 through 444736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval443712 : Range fixed 443712 128 := verified_hot (by decide +kernel)
private theorem interval443840 : Range fixed 443840 128 := verified_hot (by decide +kernel)
private theorem interval443968 : Range fixed 443968 128 := verified_hot (by decide +kernel)
private theorem interval444096 : Range fixed 444096 128 := verified_hot (by decide +kernel)
private theorem interval444224 : Range fixed 444224 128 := verified_hot (by decide +kernel)
private theorem interval444352 : Range fixed 444352 128 := verified_hot (by decide +kernel)
private theorem interval444480 : Range fixed 444480 128 := verified_hot (by decide +kernel)
private theorem interval444608 : Range fixed 444608 128 := verified_hot (by decide +kernel)

theorem page431 : Range fixed 443712 1024 :=
  (((interval443712.append interval443840).append (interval443968.append interval444096)).append ((interval444224.append interval444352).append (interval444480.append interval444608)))

end Sic4.Anchor.Replay.GraphTrace
