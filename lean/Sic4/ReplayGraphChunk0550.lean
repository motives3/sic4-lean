import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 565569 through 566592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval565568 : Range fixed 565568 128 := verified_hot (by decide +kernel)
private theorem interval565696 : Range fixed 565696 128 := verified_hot (by decide +kernel)
private theorem interval565824 : Range fixed 565824 128 := verified_hot (by decide +kernel)
private theorem interval565952 : Range fixed 565952 128 := verified_hot (by decide +kernel)
private theorem interval566080 : Range fixed 566080 128 := verified_hot (by decide +kernel)
private theorem interval566208 : Range fixed 566208 128 := verified_hot (by decide +kernel)
private theorem interval566336 : Range fixed 566336 128 := verified_hot (by decide +kernel)
private theorem interval566464 : Range fixed 566464 128 := verified_hot (by decide +kernel)

theorem page550 : Range fixed 565568 1024 :=
  (((interval565568.append interval565696).append (interval565824.append interval565952)).append ((interval566080.append interval566208).append (interval566336.append interval566464)))

end Sic4.Anchor.Replay.GraphTrace
