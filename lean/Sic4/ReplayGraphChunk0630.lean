import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 647489 through 648512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval647488 : Range fixed 647488 128 := verified_hot (by decide +kernel)
private theorem interval647616 : Range fixed 647616 128 := verified_hot (by decide +kernel)
private theorem interval647744 : Range fixed 647744 128 := verified_hot (by decide +kernel)
private theorem interval647872 : Range fixed 647872 128 := verified_hot (by decide +kernel)
private theorem interval648000 : Range fixed 648000 128 := verified_hot (by decide +kernel)
private theorem interval648128 : Range fixed 648128 128 := verified_hot (by decide +kernel)
private theorem interval648256 : Range fixed 648256 128 := verified_hot (by decide +kernel)
private theorem interval648384 : Range fixed 648384 128 := verified_hot (by decide +kernel)

theorem page630 : Range fixed 647488 1024 :=
  (((interval647488.append interval647616).append (interval647744.append interval647872)).append ((interval648000.append interval648128).append (interval648256.append interval648384)))

end Sic4.Anchor.Replay.GraphTrace
