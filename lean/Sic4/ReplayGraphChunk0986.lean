import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1012033 through 1013056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1012032 : Range fixed 1012032 128 := verified_hot (by decide +kernel)
private theorem interval1012160 : Range fixed 1012160 128 := verified_hot (by decide +kernel)
private theorem interval1012288 : Range fixed 1012288 128 := verified_hot (by decide +kernel)
private theorem interval1012416 : Range fixed 1012416 128 := verified_hot (by decide +kernel)
private theorem interval1012544 : Range fixed 1012544 128 := verified_hot (by decide +kernel)
private theorem interval1012672 : Range fixed 1012672 128 := verified_hot (by decide +kernel)
private theorem interval1012800 : Range fixed 1012800 128 := verified_hot (by decide +kernel)
private theorem interval1012928 : Range fixed 1012928 128 := verified_hot (by decide +kernel)

theorem page986 : Range fixed 1012032 1024 :=
  (((interval1012032.append interval1012160).append (interval1012288.append interval1012416)).append ((interval1012544.append interval1012672).append (interval1012800.append interval1012928)))

end Sic4.Anchor.Replay.GraphTrace
