import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 333121 through 334144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval333120 : Range fixed 333120 128 := verified_hot (by decide +kernel)
private theorem interval333248 : Range fixed 333248 128 := verified_hot (by decide +kernel)
private theorem interval333376 : Range fixed 333376 128 := verified_hot (by decide +kernel)
private theorem interval333504 : Range fixed 333504 128 := verified_hot (by decide +kernel)
private theorem interval333632 : Range fixed 333632 128 := verified_hot (by decide +kernel)
private theorem interval333760 : Range fixed 333760 128 := verified_hot (by decide +kernel)
private theorem interval333888 : Range fixed 333888 128 := verified_hot (by decide +kernel)
private theorem interval334016 : Range fixed 334016 128 := verified_hot (by decide +kernel)

theorem page323 : Range fixed 333120 1024 :=
  (((interval333120.append interval333248).append (interval333376.append interval333504)).append ((interval333632.append interval333760).append (interval333888.append interval334016)))

end Sic4.Anchor.Replay.GraphTrace
