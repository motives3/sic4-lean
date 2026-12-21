import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1074497 through 1075520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1074496 : Range fixed 1074496 128 := verified_hot (by decide +kernel)
private theorem interval1074624 : Range fixed 1074624 128 := verified_hot (by decide +kernel)
private theorem interval1074752 : Range fixed 1074752 128 := verified_hot (by decide +kernel)
private theorem interval1074880 : Range fixed 1074880 128 := verified_hot (by decide +kernel)
private theorem interval1075008 : Range fixed 1075008 128 := verified_hot (by decide +kernel)
private theorem interval1075136 : Range fixed 1075136 128 := verified_hot (by decide +kernel)
private theorem interval1075264 : Range fixed 1075264 128 := verified_hot (by decide +kernel)
private theorem interval1075392 : Range fixed 1075392 128 := verified_hot (by decide +kernel)

theorem page1047 : Range fixed 1074496 1024 :=
  (((interval1074496.append interval1074624).append (interval1074752.append interval1074880)).append ((interval1075008.append interval1075136).append (interval1075264.append interval1075392)))

end Sic4.Anchor.Replay.GraphTrace
