import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 265537 through 266560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval265536 : Range fixed 265536 128 := verified_hot (by decide +kernel)
private theorem interval265664 : Range fixed 265664 128 := verified_hot (by decide +kernel)
private theorem interval265792 : Range fixed 265792 128 := verified_hot (by decide +kernel)
private theorem interval265920 : Range fixed 265920 128 := verified_hot (by decide +kernel)
private theorem interval266048 : Range fixed 266048 128 := verified_hot (by decide +kernel)
private theorem interval266176 : Range fixed 266176 128 := verified_hot (by decide +kernel)
private theorem interval266304 : Range fixed 266304 128 := verified_hot (by decide +kernel)
private theorem interval266432 : Range fixed 266432 128 := verified_hot (by decide +kernel)

theorem page257 : Range fixed 265536 1024 :=
  (((interval265536.append interval265664).append (interval265792.append interval265920)).append ((interval266048.append interval266176).append (interval266304.append interval266432)))

end Sic4.Anchor.Replay.GraphTrace
