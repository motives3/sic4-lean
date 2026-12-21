import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 396609 through 397632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval396608 : Range fixed 396608 128 := verified_hot (by decide +kernel)
private theorem interval396736 : Range fixed 396736 128 := verified_hot (by decide +kernel)
private theorem interval396864 : Range fixed 396864 128 := verified_hot (by decide +kernel)
private theorem interval396992 : Range fixed 396992 128 := verified_hot (by decide +kernel)
private theorem interval397120 : Range fixed 397120 128 := verified_hot (by decide +kernel)
private theorem interval397248 : Range fixed 397248 128 := verified_hot (by decide +kernel)
private theorem interval397376 : Range fixed 397376 128 := verified_hot (by decide +kernel)
private theorem interval397504 : Range fixed 397504 128 := verified_hot (by decide +kernel)

theorem page385 : Range fixed 396608 1024 :=
  (((interval396608.append interval396736).append (interval396864.append interval396992)).append ((interval397120.append interval397248).append (interval397376.append interval397504)))

end Sic4.Anchor.Replay.GraphTrace
