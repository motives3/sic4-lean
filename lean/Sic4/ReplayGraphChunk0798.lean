import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 819521 through 820544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval819520 : Range fixed 819520 128 := verified_hot (by decide +kernel)
private theorem interval819648 : Range fixed 819648 128 := verified_hot (by decide +kernel)
private theorem interval819776 : Range fixed 819776 128 := verified_hot (by decide +kernel)
private theorem interval819904 : Range fixed 819904 128 := verified_hot (by decide +kernel)
private theorem interval820032 : Range fixed 820032 128 := verified_hot (by decide +kernel)
private theorem interval820160 : Range fixed 820160 128 := verified_hot (by decide +kernel)
private theorem interval820288 : Range fixed 820288 128 := verified_hot (by decide +kernel)
private theorem interval820416 : Range fixed 820416 128 := verified_hot (by decide +kernel)

theorem page798 : Range fixed 819520 1024 :=
  (((interval819520.append interval819648).append (interval819776.append interval819904)).append ((interval820032.append interval820160).append (interval820288.append interval820416)))

end Sic4.Anchor.Replay.GraphTrace
