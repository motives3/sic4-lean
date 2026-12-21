import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1040705 through 1041728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1040704 : Range fixed 1040704 128 := verified_hot (by decide +kernel)
private theorem interval1040832 : Range fixed 1040832 128 := verified_hot (by decide +kernel)
private theorem interval1040960 : Range fixed 1040960 128 := verified_hot (by decide +kernel)
private theorem interval1041088 : Range fixed 1041088 128 := verified_hot (by decide +kernel)
private theorem interval1041216 : Range fixed 1041216 128 := verified_hot (by decide +kernel)
private theorem interval1041344 : Range fixed 1041344 128 := verified_hot (by decide +kernel)
private theorem interval1041472 : Range fixed 1041472 128 := verified_hot (by decide +kernel)
private theorem interval1041600 : Range fixed 1041600 128 := verified_hot (by decide +kernel)

theorem page1014 : Range fixed 1040704 1024 :=
  (((interval1040704.append interval1040832).append (interval1040960.append interval1041088)).append ((interval1041216.append interval1041344).append (interval1041472.append interval1041600)))

end Sic4.Anchor.Replay.GraphTrace
