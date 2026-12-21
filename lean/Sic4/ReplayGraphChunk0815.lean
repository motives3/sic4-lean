import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 836929 through 837952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval836928 : Range fixed 836928 128 := verified_hot (by decide +kernel)
private theorem interval837056 : Range fixed 837056 128 := verified_hot (by decide +kernel)
private theorem interval837184 : Range fixed 837184 128 := verified_hot (by decide +kernel)
private theorem interval837312 : Range fixed 837312 128 := verified_hot (by decide +kernel)
private theorem interval837440 : Range fixed 837440 128 := verified_hot (by decide +kernel)
private theorem interval837568 : Range fixed 837568 128 := verified_hot (by decide +kernel)
private theorem interval837696 : Range fixed 837696 128 := verified_hot (by decide +kernel)
private theorem interval837824 : Range fixed 837824 128 := verified_hot (by decide +kernel)

theorem page815 : Range fixed 836928 1024 :=
  (((interval836928.append interval837056).append (interval837184.append interval837312)).append ((interval837440.append interval837568).append (interval837696.append interval837824)))

end Sic4.Anchor.Replay.GraphTrace
