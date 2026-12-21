import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 500033 through 501056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval500032 : Range fixed 500032 128 := verified_hot (by decide +kernel)
private theorem interval500160 : Range fixed 500160 128 := verified_hot (by decide +kernel)
private theorem interval500288 : Range fixed 500288 128 := verified_hot (by decide +kernel)
private theorem interval500416 : Range fixed 500416 128 := verified_hot (by decide +kernel)
private theorem interval500544 : Range fixed 500544 128 := verified_hot (by decide +kernel)
private theorem interval500672 : Range fixed 500672 128 := verified_hot (by decide +kernel)
private theorem interval500800 : Range fixed 500800 128 := verified_hot (by decide +kernel)
private theorem interval500928 : Range fixed 500928 128 := verified_hot (by decide +kernel)

theorem page486 : Range fixed 500032 1024 :=
  (((interval500032.append interval500160).append (interval500288.append interval500416)).append ((interval500544.append interval500672).append (interval500800.append interval500928)))

end Sic4.Anchor.Replay.GraphTrace
