import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1014081 through 1015104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1014080 : Range fixed 1014080 128 := verified_hot (by decide +kernel)
private theorem interval1014208 : Range fixed 1014208 128 := verified_hot (by decide +kernel)
private theorem interval1014336 : Range fixed 1014336 128 := verified_hot (by decide +kernel)
private theorem interval1014464 : Range fixed 1014464 128 := verified_hot (by decide +kernel)
private theorem interval1014592 : Range fixed 1014592 128 := verified_hot (by decide +kernel)
private theorem interval1014720 : Range fixed 1014720 128 := verified_hot (by decide +kernel)
private theorem interval1014848 : Range fixed 1014848 128 := verified_hot (by decide +kernel)
private theorem interval1014976 : Range fixed 1014976 128 := verified_hot (by decide +kernel)

theorem page988 : Range fixed 1014080 1024 :=
  (((interval1014080.append interval1014208).append (interval1014336.append interval1014464)).append ((interval1014592.append interval1014720).append (interval1014848.append interval1014976)))

end Sic4.Anchor.Replay.GraphTrace
