import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 708929 through 709952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval708928 : Range fixed 708928 128 := verified_hot (by decide +kernel)
private theorem interval709056 : Range fixed 709056 128 := verified_hot (by decide +kernel)
private theorem interval709184 : Range fixed 709184 128 := verified_hot (by decide +kernel)
private theorem interval709312 : Range fixed 709312 128 := verified_hot (by decide +kernel)
private theorem interval709440 : Range fixed 709440 128 := verified_hot (by decide +kernel)
private theorem interval709568 : Range fixed 709568 128 := verified_hot (by decide +kernel)
private theorem interval709696 : Range fixed 709696 128 := verified_hot (by decide +kernel)
private theorem interval709824 : Range fixed 709824 128 := verified_hot (by decide +kernel)

theorem page690 : Range fixed 708928 1024 :=
  (((interval708928.append interval709056).append (interval709184.append interval709312)).append ((interval709440.append interval709568).append (interval709696.append interval709824)))

end Sic4.Anchor.Replay.GraphTrace
