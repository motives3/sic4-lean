import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 554305 through 555328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval554304 : Range fixed 554304 128 := verified_hot (by decide +kernel)
private theorem interval554432 : Range fixed 554432 128 := verified_hot (by decide +kernel)
private theorem interval554560 : Range fixed 554560 128 := verified_hot (by decide +kernel)
private theorem interval554688 : Range fixed 554688 128 := verified_hot (by decide +kernel)
private theorem interval554816 : Range fixed 554816 128 := verified_hot (by decide +kernel)
private theorem interval554944 : Range fixed 554944 128 := verified_hot (by decide +kernel)
private theorem interval555072 : Range fixed 555072 128 := verified_hot (by decide +kernel)
private theorem interval555200 : Range fixed 555200 128 := verified_hot (by decide +kernel)

theorem page539 : Range fixed 554304 1024 :=
  (((interval554304.append interval554432).append (interval554560.append interval554688)).append ((interval554816.append interval554944).append (interval555072.append interval555200)))

end Sic4.Anchor.Replay.GraphTrace
