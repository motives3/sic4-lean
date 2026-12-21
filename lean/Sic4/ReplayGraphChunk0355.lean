import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 365889 through 366912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval365888 : Range fixed 365888 128 := verified_hot (by decide +kernel)
private theorem interval366016 : Range fixed 366016 128 := verified_hot (by decide +kernel)
private theorem interval366144 : Range fixed 366144 128 := verified_hot (by decide +kernel)
private theorem interval366272 : Range fixed 366272 128 := verified_hot (by decide +kernel)
private theorem interval366400 : Range fixed 366400 128 := verified_hot (by decide +kernel)
private theorem interval366528 : Range fixed 366528 128 := verified_hot (by decide +kernel)
private theorem interval366656 : Range fixed 366656 128 := verified_hot (by decide +kernel)
private theorem interval366784 : Range fixed 366784 128 := verified_hot (by decide +kernel)

theorem page355 : Range fixed 365888 1024 :=
  (((interval365888.append interval366016).append (interval366144.append interval366272)).append ((interval366400.append interval366528).append (interval366656.append interval366784)))

end Sic4.Anchor.Replay.GraphTrace
