import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 772417 through 773440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval772416 : Range fixed 772416 128 := verified_hot (by decide +kernel)
private theorem interval772544 : Range fixed 772544 128 := verified_hot (by decide +kernel)
private theorem interval772672 : Range fixed 772672 128 := verified_hot (by decide +kernel)
private theorem interval772800 : Range fixed 772800 128 := verified_hot (by decide +kernel)
private theorem interval772928 : Range fixed 772928 128 := verified_hot (by decide +kernel)
private theorem interval773056 : Range fixed 773056 128 := verified_hot (by decide +kernel)
private theorem interval773184 : Range fixed 773184 128 := verified_hot (by decide +kernel)
private theorem interval773312 : Range fixed 773312 128 := verified_hot (by decide +kernel)

theorem page752 : Range fixed 772416 1024 :=
  (((interval772416.append interval772544).append (interval772672.append interval772800)).append ((interval772928.append interval773056).append (interval773184.append interval773312)))

end Sic4.Anchor.Replay.GraphTrace
