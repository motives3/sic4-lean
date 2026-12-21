import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 233793 through 234816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval233792 : Range fixed 233792 128 := verified_hot (by decide +kernel)
private theorem interval233920 : Range fixed 233920 128 := verified_hot (by decide +kernel)
private theorem interval234048 : Range fixed 234048 128 := verified_hot (by decide +kernel)
private theorem interval234176 : Range fixed 234176 128 := verified_hot (by decide +kernel)
private theorem interval234304 : Range fixed 234304 128 := verified_hot (by decide +kernel)
private theorem interval234432 : Range fixed 234432 128 := verified_hot (by decide +kernel)
private theorem interval234560 : Range fixed 234560 128 := verified_hot (by decide +kernel)
private theorem interval234688 : Range fixed 234688 128 := verified_hot (by decide +kernel)

theorem page226 : Range fixed 233792 1024 :=
  (((interval233792.append interval233920).append (interval234048.append interval234176)).append ((interval234304.append interval234432).append (interval234560.append interval234688)))

end Sic4.Anchor.Replay.GraphTrace
