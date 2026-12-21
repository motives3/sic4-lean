import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 946497 through 947520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval946496 : Range fixed 946496 128 := verified_hot (by decide +kernel)
private theorem interval946624 : Range fixed 946624 128 := verified_hot (by decide +kernel)
private theorem interval946752 : Range fixed 946752 128 := verified_hot (by decide +kernel)
private theorem interval946880 : Range fixed 946880 128 := verified_hot (by decide +kernel)
private theorem interval947008 : Range fixed 947008 128 := verified_hot (by decide +kernel)
private theorem interval947136 : Range fixed 947136 128 := verified_hot (by decide +kernel)
private theorem interval947264 : Range fixed 947264 128 := verified_hot (by decide +kernel)
private theorem interval947392 : Range fixed 947392 128 := verified_hot (by decide +kernel)

theorem page922 : Range fixed 946496 1024 :=
  (((interval946496.append interval946624).append (interval946752.append interval946880)).append ((interval947008.append interval947136).append (interval947264.append interval947392)))

end Sic4.Anchor.Replay.GraphTrace
