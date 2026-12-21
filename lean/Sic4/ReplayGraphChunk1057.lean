import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1084737 through 1085760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1084736 : Range fixed 1084736 128 := verified_hot (by decide +kernel)
private theorem interval1084864 : Range fixed 1084864 128 := verified_hot (by decide +kernel)
private theorem interval1084992 : Range fixed 1084992 128 := verified_hot (by decide +kernel)
private theorem interval1085120 : Range fixed 1085120 128 := verified_hot (by decide +kernel)
private theorem interval1085248 : Range fixed 1085248 128 := verified_hot (by decide +kernel)
private theorem interval1085376 : Range fixed 1085376 128 := verified_hot (by decide +kernel)
private theorem interval1085504 : Range fixed 1085504 128 := verified_hot (by decide +kernel)
private theorem interval1085632 : Range fixed 1085632 128 := verified_hot (by decide +kernel)

theorem page1057 : Range fixed 1084736 1024 :=
  (((interval1084736.append interval1084864).append (interval1084992.append interval1085120)).append ((interval1085248.append interval1085376).append (interval1085504.append interval1085632)))

end Sic4.Anchor.Replay.GraphTrace
