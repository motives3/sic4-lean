import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1068353 through 1069376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1068352 : Range fixed 1068352 128 := verified_hot (by decide +kernel)
private theorem interval1068480 : Range fixed 1068480 128 := verified_hot (by decide +kernel)
private theorem interval1068608 : Range fixed 1068608 128 := verified_hot (by decide +kernel)
private theorem interval1068736 : Range fixed 1068736 128 := verified_hot (by decide +kernel)
private theorem interval1068864 : Range fixed 1068864 128 := verified_hot (by decide +kernel)
private theorem interval1068992 : Range fixed 1068992 128 := verified_hot (by decide +kernel)
private theorem interval1069120 : Range fixed 1069120 128 := verified_hot (by decide +kernel)
private theorem interval1069248 : Range fixed 1069248 128 := verified_hot (by decide +kernel)

theorem page1041 : Range fixed 1068352 1024 :=
  (((interval1068352.append interval1068480).append (interval1068608.append interval1068736)).append ((interval1068864.append interval1068992).append (interval1069120.append interval1069248)))

end Sic4.Anchor.Replay.GraphTrace
