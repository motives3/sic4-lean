import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1042753 through 1043776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1042752 : Range fixed 1042752 128 := verified_hot (by decide +kernel)
private theorem interval1042880 : Range fixed 1042880 128 := verified_hot (by decide +kernel)
private theorem interval1043008 : Range fixed 1043008 128 := verified_hot (by decide +kernel)
private theorem interval1043136 : Range fixed 1043136 128 := verified_hot (by decide +kernel)
private theorem interval1043264 : Range fixed 1043264 128 := verified_hot (by decide +kernel)
private theorem interval1043392 : Range fixed 1043392 128 := verified_hot (by decide +kernel)
private theorem interval1043520 : Range fixed 1043520 128 := verified_hot (by decide +kernel)
private theorem interval1043648 : Range fixed 1043648 128 := verified_hot (by decide +kernel)

theorem page1016 : Range fixed 1042752 1024 :=
  (((interval1042752.append interval1042880).append (interval1043008.append interval1043136)).append ((interval1043264.append interval1043392).append (interval1043520.append interval1043648)))

end Sic4.Anchor.Replay.GraphTrace
