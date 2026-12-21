import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1001793 through 1002816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1001792 : Range fixed 1001792 128 := verified_hot (by decide +kernel)
private theorem interval1001920 : Range fixed 1001920 128 := verified_hot (by decide +kernel)
private theorem interval1002048 : Range fixed 1002048 128 := verified_hot (by decide +kernel)
private theorem interval1002176 : Range fixed 1002176 128 := verified_hot (by decide +kernel)
private theorem interval1002304 : Range fixed 1002304 128 := verified_hot (by decide +kernel)
private theorem interval1002432 : Range fixed 1002432 128 := verified_hot (by decide +kernel)
private theorem interval1002560 : Range fixed 1002560 128 := verified_hot (by decide +kernel)
private theorem interval1002688 : Range fixed 1002688 128 := verified_hot (by decide +kernel)

theorem page976 : Range fixed 1001792 1024 :=
  (((interval1001792.append interval1001920).append (interval1002048.append interval1002176)).append ((interval1002304.append interval1002432).append (interval1002560.append interval1002688)))

end Sic4.Anchor.Replay.GraphTrace
