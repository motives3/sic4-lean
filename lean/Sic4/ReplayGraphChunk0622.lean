import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 639297 through 640320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval639296 : Range fixed 639296 128 := verified_hot (by decide +kernel)
private theorem interval639424 : Range fixed 639424 128 := verified_hot (by decide +kernel)
private theorem interval639552 : Range fixed 639552 128 := verified_hot (by decide +kernel)
private theorem interval639680 : Range fixed 639680 128 := verified_hot (by decide +kernel)
private theorem interval639808 : Range fixed 639808 128 := verified_hot (by decide +kernel)
private theorem interval639936 : Range fixed 639936 128 := verified_hot (by decide +kernel)
private theorem interval640064 : Range fixed 640064 128 := verified_hot (by decide +kernel)
private theorem interval640192 : Range fixed 640192 128 := verified_hot (by decide +kernel)

theorem page622 : Range fixed 639296 1024 :=
  (((interval639296.append interval639424).append (interval639552.append interval639680)).append ((interval639808.append interval639936).append (interval640064.append interval640192)))

end Sic4.Anchor.Replay.GraphTrace
