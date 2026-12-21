import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 4417 through 5440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval4416 : Range fixed 4416 128 := verified_hot (by decide +kernel)
private theorem interval4544 : Range fixed 4544 128 := verified_hot (by decide +kernel)
private theorem interval4672 : Range fixed 4672 128 := verified_hot (by decide +kernel)
private theorem interval4800 : Range fixed 4800 128 := verified_hot (by decide +kernel)
private theorem interval4928 : Range fixed 4928 128 := verified_hot (by decide +kernel)
private theorem interval5056 : Range fixed 5056 128 := verified_hot (by decide +kernel)
private theorem interval5184 : Range fixed 5184 128 := verified_hot (by decide +kernel)
private theorem interval5312 : Range fixed 5312 128 := verified_hot (by decide +kernel)

theorem page2 : Range fixed 4416 1024 :=
  (((interval4416.append interval4544).append (interval4672.append interval4800)).append ((interval4928.append interval5056).append (interval5184.append interval5312)))

end Sic4.Anchor.Replay.GraphTrace
