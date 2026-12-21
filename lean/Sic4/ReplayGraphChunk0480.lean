import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 493889 through 494912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval493888 : Range fixed 493888 128 := verified_hot (by decide +kernel)
private theorem interval494016 : Range fixed 494016 128 := verified_hot (by decide +kernel)
private theorem interval494144 : Range fixed 494144 128 := verified_hot (by decide +kernel)
private theorem interval494272 : Range fixed 494272 128 := verified_hot (by decide +kernel)
private theorem interval494400 : Range fixed 494400 128 := verified_hot (by decide +kernel)
private theorem interval494528 : Range fixed 494528 128 := verified_hot (by decide +kernel)
private theorem interval494656 : Range fixed 494656 128 := verified_hot (by decide +kernel)
private theorem interval494784 : Range fixed 494784 128 := verified_hot (by decide +kernel)

theorem page480 : Range fixed 493888 1024 :=
  (((interval493888.append interval494016).append (interval494144.append interval494272)).append ((interval494400.append interval494528).append (interval494656.append interval494784)))

end Sic4.Anchor.Replay.GraphTrace
