import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 877889 through 878912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval877888 : Range fixed 877888 128 := verified_hot (by decide +kernel)
private theorem interval878016 : Range fixed 878016 128 := verified_hot (by decide +kernel)
private theorem interval878144 : Range fixed 878144 128 := verified_hot (by decide +kernel)
private theorem interval878272 : Range fixed 878272 128 := verified_hot (by decide +kernel)
private theorem interval878400 : Range fixed 878400 128 := verified_hot (by decide +kernel)
private theorem interval878528 : Range fixed 878528 128 := verified_hot (by decide +kernel)
private theorem interval878656 : Range fixed 878656 128 := verified_hot (by decide +kernel)
private theorem interval878784 : Range fixed 878784 128 := verified_hot (by decide +kernel)

theorem page855 : Range fixed 877888 1024 :=
  (((interval877888.append interval878016).append (interval878144.append interval878272)).append ((interval878400.append interval878528).append (interval878656.append interval878784)))

end Sic4.Anchor.Replay.GraphTrace
