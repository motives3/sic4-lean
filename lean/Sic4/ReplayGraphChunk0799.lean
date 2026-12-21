import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 820545 through 821568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval820544 : Range fixed 820544 128 := verified_hot (by decide +kernel)
private theorem interval820672 : Range fixed 820672 128 := verified_hot (by decide +kernel)
private theorem interval820800 : Range fixed 820800 128 := verified_hot (by decide +kernel)
private theorem interval820928 : Range fixed 820928 128 := verified_hot (by decide +kernel)
private theorem interval821056 : Range fixed 821056 128 := verified_hot (by decide +kernel)
private theorem interval821184 : Range fixed 821184 128 := verified_hot (by decide +kernel)
private theorem interval821312 : Range fixed 821312 128 := verified_hot (by decide +kernel)
private theorem interval821440 : Range fixed 821440 128 := verified_hot (by decide +kernel)

theorem page799 : Range fixed 820544 1024 :=
  (((interval820544.append interval820672).append (interval820800.append interval820928)).append ((interval821056.append interval821184).append (interval821312.append interval821440)))

end Sic4.Anchor.Replay.GraphTrace
