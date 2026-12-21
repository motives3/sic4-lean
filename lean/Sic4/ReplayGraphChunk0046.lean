import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 49473 through 50496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval49472 : Range fixed 49472 128 := verified_hot (by decide +kernel)
private theorem interval49600 : Range fixed 49600 128 := verified_hot (by decide +kernel)
private theorem interval49728 : Range fixed 49728 128 := verified_hot (by decide +kernel)
private theorem interval49856 : Range fixed 49856 128 := verified_hot (by decide +kernel)
private theorem interval49984 : Range fixed 49984 128 := verified_hot (by decide +kernel)
private theorem interval50112 : Range fixed 50112 128 := verified_hot (by decide +kernel)
private theorem interval50240 : Range fixed 50240 128 := verified_hot (by decide +kernel)
private theorem interval50368 : Range fixed 50368 128 := verified_hot (by decide +kernel)

theorem page46 : Range fixed 49472 1024 :=
  (((interval49472.append interval49600).append (interval49728.append interval49856)).append ((interval49984.append interval50112).append (interval50240.append interval50368)))

end Sic4.Anchor.Replay.GraphTrace
