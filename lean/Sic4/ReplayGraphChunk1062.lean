import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1089857 through 1090840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1089856 : Range fixed 1089856 128 := verified_hot (by decide +kernel)
private theorem interval1089984 : Range fixed 1089984 128 := verified_hot (by decide +kernel)
private theorem interval1090112 : Range fixed 1090112 128 := verified_hot (by decide +kernel)
private theorem interval1090240 : Range fixed 1090240 128 := verified_hot (by decide +kernel)
private theorem interval1090368 : Range fixed 1090368 128 := verified_hot (by decide +kernel)
private theorem interval1090496 : Range fixed 1090496 128 := verified_hot (by decide +kernel)
private theorem interval1090624 : Range fixed 1090624 128 := verified_hot (by decide +kernel)
private theorem interval1090752 : Range fixed 1090752 88 := verified_hot (by decide +kernel)

theorem page1062 : Range fixed 1089856 984 :=
  (((interval1089856.append interval1089984).append (interval1090112.append interval1090240)).append ((interval1090368.append interval1090496).append (interval1090624.append interval1090752)))

end Sic4.Anchor.Replay.GraphTrace
