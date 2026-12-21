import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 910657 through 911680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval910656 : Range fixed 910656 128 := verified_hot (by decide +kernel)
private theorem interval910784 : Range fixed 910784 128 := verified_hot (by decide +kernel)
private theorem interval910912 : Range fixed 910912 128 := verified_hot (by decide +kernel)
private theorem interval911040 : Range fixed 911040 128 := verified_hot (by decide +kernel)
private theorem interval911168 : Range fixed 911168 128 := verified_hot (by decide +kernel)
private theorem interval911296 : Range fixed 911296 128 := verified_hot (by decide +kernel)
private theorem interval911424 : Range fixed 911424 128 := verified_hot (by decide +kernel)
private theorem interval911552 : Range fixed 911552 128 := verified_hot (by decide +kernel)

theorem page887 : Range fixed 910656 1024 :=
  (((interval910656.append interval910784).append (interval910912.append interval911040)).append ((interval911168.append interval911296).append (interval911424.append interval911552)))

end Sic4.Anchor.Replay.GraphTrace
