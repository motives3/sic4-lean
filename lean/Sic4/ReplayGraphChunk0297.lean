import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 306497 through 307520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval306496 : Range fixed 306496 128 := verified_hot (by decide +kernel)
private theorem interval306624 : Range fixed 306624 128 := verified_hot (by decide +kernel)
private theorem interval306752 : Range fixed 306752 128 := verified_hot (by decide +kernel)
private theorem interval306880 : Range fixed 306880 128 := verified_hot (by decide +kernel)
private theorem interval307008 : Range fixed 307008 128 := verified_hot (by decide +kernel)
private theorem interval307136 : Range fixed 307136 128 := verified_hot (by decide +kernel)
private theorem interval307264 : Range fixed 307264 128 := verified_hot (by decide +kernel)
private theorem interval307392 : Range fixed 307392 128 := verified_hot (by decide +kernel)

theorem page297 : Range fixed 306496 1024 :=
  (((interval306496.append interval306624).append (interval306752.append interval306880)).append ((interval307008.append interval307136).append (interval307264.append interval307392)))

end Sic4.Anchor.Replay.GraphTrace
