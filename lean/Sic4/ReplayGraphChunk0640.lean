import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 657729 through 658752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval657728 : Range fixed 657728 128 := verified_hot (by decide +kernel)
private theorem interval657856 : Range fixed 657856 128 := verified_hot (by decide +kernel)
private theorem interval657984 : Range fixed 657984 128 := verified_hot (by decide +kernel)
private theorem interval658112 : Range fixed 658112 128 := verified_hot (by decide +kernel)
private theorem interval658240 : Range fixed 658240 128 := verified_hot (by decide +kernel)
private theorem interval658368 : Range fixed 658368 128 := verified_hot (by decide +kernel)
private theorem interval658496 : Range fixed 658496 128 := verified_hot (by decide +kernel)
private theorem interval658624 : Range fixed 658624 128 := verified_hot (by decide +kernel)

theorem page640 : Range fixed 657728 1024 :=
  (((interval657728.append interval657856).append (interval657984.append interval658112)).append ((interval658240.append interval658368).append (interval658496.append interval658624)))

end Sic4.Anchor.Replay.GraphTrace
