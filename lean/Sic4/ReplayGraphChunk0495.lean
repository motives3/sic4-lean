import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 509249 through 510272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval509248 : Range fixed 509248 128 := verified_hot (by decide +kernel)
private theorem interval509376 : Range fixed 509376 128 := verified_hot (by decide +kernel)
private theorem interval509504 : Range fixed 509504 128 := verified_hot (by decide +kernel)
private theorem interval509632 : Range fixed 509632 128 := verified_hot (by decide +kernel)
private theorem interval509760 : Range fixed 509760 128 := verified_hot (by decide +kernel)
private theorem interval509888 : Range fixed 509888 128 := verified_hot (by decide +kernel)
private theorem interval510016 : Range fixed 510016 128 := verified_hot (by decide +kernel)
private theorem interval510144 : Range fixed 510144 128 := verified_hot (by decide +kernel)

theorem page495 : Range fixed 509248 1024 :=
  (((interval509248.append interval509376).append (interval509504.append interval509632)).append ((interval509760.append interval509888).append (interval510016.append interval510144)))

end Sic4.Anchor.Replay.GraphTrace
