import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 258369 through 259392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval258368 : Range fixed 258368 128 := verified_hot (by decide +kernel)
private theorem interval258496 : Range fixed 258496 128 := verified_hot (by decide +kernel)
private theorem interval258624 : Range fixed 258624 128 := verified_hot (by decide +kernel)
private theorem interval258752 : Range fixed 258752 128 := verified_hot (by decide +kernel)
private theorem interval258880 : Range fixed 258880 128 := verified_hot (by decide +kernel)
private theorem interval259008 : Range fixed 259008 128 := verified_hot (by decide +kernel)
private theorem interval259136 : Range fixed 259136 128 := verified_hot (by decide +kernel)
private theorem interval259264 : Range fixed 259264 128 := verified_hot (by decide +kernel)

theorem page250 : Range fixed 258368 1024 :=
  (((interval258368.append interval258496).append (interval258624.append interval258752)).append ((interval258880.append interval259008).append (interval259136.append interval259264)))

end Sic4.Anchor.Replay.GraphTrace
