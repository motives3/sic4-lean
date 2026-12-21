import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 833857 through 834880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval833856 : Range fixed 833856 128 := verified_hot (by decide +kernel)
private theorem interval833984 : Range fixed 833984 128 := verified_hot (by decide +kernel)
private theorem interval834112 : Range fixed 834112 128 := verified_hot (by decide +kernel)
private theorem interval834240 : Range fixed 834240 128 := verified_hot (by decide +kernel)
private theorem interval834368 : Range fixed 834368 128 := verified_hot (by decide +kernel)
private theorem interval834496 : Range fixed 834496 128 := verified_hot (by decide +kernel)
private theorem interval834624 : Range fixed 834624 128 := verified_hot (by decide +kernel)
private theorem interval834752 : Range fixed 834752 128 := verified_hot (by decide +kernel)

theorem page812 : Range fixed 833856 1024 :=
  (((interval833856.append interval833984).append (interval834112.append interval834240)).append ((interval834368.append interval834496).append (interval834624.append interval834752)))

end Sic4.Anchor.Replay.GraphTrace
