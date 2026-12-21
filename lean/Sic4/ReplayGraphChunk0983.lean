import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1008961 through 1009984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1008960 : Range fixed 1008960 128 := verified_hot (by decide +kernel)
private theorem interval1009088 : Range fixed 1009088 128 := verified_hot (by decide +kernel)
private theorem interval1009216 : Range fixed 1009216 128 := verified_hot (by decide +kernel)
private theorem interval1009344 : Range fixed 1009344 128 := verified_hot (by decide +kernel)
private theorem interval1009472 : Range fixed 1009472 128 := verified_hot (by decide +kernel)
private theorem interval1009600 : Range fixed 1009600 128 := verified_hot (by decide +kernel)
private theorem interval1009728 : Range fixed 1009728 128 := verified_hot (by decide +kernel)
private theorem interval1009856 : Range fixed 1009856 128 := verified_hot (by decide +kernel)

theorem page983 : Range fixed 1008960 1024 :=
  (((interval1008960.append interval1009088).append (interval1009216.append interval1009344)).append ((interval1009472.append interval1009600).append (interval1009728.append interval1009856)))

end Sic4.Anchor.Replay.GraphTrace
