import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 181569 through 182592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval181568 : Range fixed 181568 128 := verified_hot (by decide +kernel)
private theorem interval181696 : Range fixed 181696 128 := verified_hot (by decide +kernel)
private theorem interval181824 : Range fixed 181824 128 := verified_hot (by decide +kernel)
private theorem interval181952 : Range fixed 181952 128 := verified_hot (by decide +kernel)
private theorem interval182080 : Range fixed 182080 128 := verified_hot (by decide +kernel)
private theorem interval182208 : Range fixed 182208 128 := verified_hot (by decide +kernel)
private theorem interval182336 : Range fixed 182336 128 := verified_hot (by decide +kernel)
private theorem interval182464 : Range fixed 182464 128 := verified_hot (by decide +kernel)

theorem page175 : Range fixed 181568 1024 :=
  (((interval181568.append interval181696).append (interval181824.append interval181952)).append ((interval182080.append interval182208).append (interval182336.append interval182464)))

end Sic4.Anchor.Replay.GraphTrace
