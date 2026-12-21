import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 947521 through 948544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval947520 : Range fixed 947520 128 := verified_hot (by decide +kernel)
private theorem interval947648 : Range fixed 947648 128 := verified_hot (by decide +kernel)
private theorem interval947776 : Range fixed 947776 128 := verified_hot (by decide +kernel)
private theorem interval947904 : Range fixed 947904 128 := verified_hot (by decide +kernel)
private theorem interval948032 : Range fixed 948032 128 := verified_hot (by decide +kernel)
private theorem interval948160 : Range fixed 948160 128 := verified_hot (by decide +kernel)
private theorem interval948288 : Range fixed 948288 128 := verified_hot (by decide +kernel)
private theorem interval948416 : Range fixed 948416 128 := verified_hot (by decide +kernel)

theorem page923 : Range fixed 947520 1024 :=
  (((interval947520.append interval947648).append (interval947776.append interval947904)).append ((interval948032.append interval948160).append (interval948288.append interval948416)))

end Sic4.Anchor.Replay.GraphTrace
