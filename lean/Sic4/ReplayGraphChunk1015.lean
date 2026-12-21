import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1041729 through 1042752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1041728 : Range fixed 1041728 128 := verified_hot (by decide +kernel)
private theorem interval1041856 : Range fixed 1041856 128 := verified_hot (by decide +kernel)
private theorem interval1041984 : Range fixed 1041984 128 := verified_hot (by decide +kernel)
private theorem interval1042112 : Range fixed 1042112 128 := verified_hot (by decide +kernel)
private theorem interval1042240 : Range fixed 1042240 128 := verified_hot (by decide +kernel)
private theorem interval1042368 : Range fixed 1042368 128 := verified_hot (by decide +kernel)
private theorem interval1042496 : Range fixed 1042496 128 := verified_hot (by decide +kernel)
private theorem interval1042624 : Range fixed 1042624 128 := verified_hot (by decide +kernel)

theorem page1015 : Range fixed 1041728 1024 :=
  (((interval1041728.append interval1041856).append (interval1041984.append interval1042112)).append ((interval1042240.append interval1042368).append (interval1042496.append interval1042624)))

end Sic4.Anchor.Replay.GraphTrace
