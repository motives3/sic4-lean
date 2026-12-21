import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1081665 through 1082688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1081664 : Range fixed 1081664 128 := verified_hot (by decide +kernel)
private theorem interval1081792 : Range fixed 1081792 128 := verified_hot (by decide +kernel)
private theorem interval1081920 : Range fixed 1081920 128 := verified_hot (by decide +kernel)
private theorem interval1082048 : Range fixed 1082048 128 := verified_hot (by decide +kernel)
private theorem interval1082176 : Range fixed 1082176 128 := verified_hot (by decide +kernel)
private theorem interval1082304 : Range fixed 1082304 128 := verified_hot (by decide +kernel)
private theorem interval1082432 : Range fixed 1082432 128 := verified_hot (by decide +kernel)
private theorem interval1082560 : Range fixed 1082560 128 := verified_hot (by decide +kernel)

theorem page1054 : Range fixed 1081664 1024 :=
  (((interval1081664.append interval1081792).append (interval1081920.append interval1082048)).append ((interval1082176.append interval1082304).append (interval1082432.append interval1082560)))

end Sic4.Anchor.Replay.GraphTrace
