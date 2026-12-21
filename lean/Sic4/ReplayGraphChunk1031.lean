import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1058113 through 1059136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1058112 : Range fixed 1058112 128 := verified_hot (by decide +kernel)
private theorem interval1058240 : Range fixed 1058240 128 := verified_hot (by decide +kernel)
private theorem interval1058368 : Range fixed 1058368 128 := verified_hot (by decide +kernel)
private theorem interval1058496 : Range fixed 1058496 128 := verified_hot (by decide +kernel)
private theorem interval1058624 : Range fixed 1058624 128 := verified_hot (by decide +kernel)
private theorem interval1058752 : Range fixed 1058752 128 := verified_hot (by decide +kernel)
private theorem interval1058880 : Range fixed 1058880 128 := verified_hot (by decide +kernel)
private theorem interval1059008 : Range fixed 1059008 128 := verified_hot (by decide +kernel)

theorem page1031 : Range fixed 1058112 1024 :=
  (((interval1058112.append interval1058240).append (interval1058368.append interval1058496)).append ((interval1058624.append interval1058752).append (interval1058880.append interval1059008)))

end Sic4.Anchor.Replay.GraphTrace
