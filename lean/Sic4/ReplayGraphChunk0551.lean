import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 566593 through 567616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval566592 : Range fixed 566592 128 := verified_hot (by decide +kernel)
private theorem interval566720 : Range fixed 566720 128 := verified_hot (by decide +kernel)
private theorem interval566848 : Range fixed 566848 128 := verified_hot (by decide +kernel)
private theorem interval566976 : Range fixed 566976 128 := verified_hot (by decide +kernel)
private theorem interval567104 : Range fixed 567104 128 := verified_hot (by decide +kernel)
private theorem interval567232 : Range fixed 567232 128 := verified_hot (by decide +kernel)
private theorem interval567360 : Range fixed 567360 128 := verified_hot (by decide +kernel)
private theorem interval567488 : Range fixed 567488 128 := verified_hot (by decide +kernel)

theorem page551 : Range fixed 566592 1024 :=
  (((interval566592.append interval566720).append (interval566848.append interval566976)).append ((interval567104.append interval567232).append (interval567360.append interval567488)))

end Sic4.Anchor.Replay.GraphTrace
