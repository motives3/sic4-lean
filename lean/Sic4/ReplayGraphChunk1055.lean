import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1082689 through 1083712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1082688 : Range fixed 1082688 128 := verified_hot (by decide +kernel)
private theorem interval1082816 : Range fixed 1082816 128 := verified_hot (by decide +kernel)
private theorem interval1082944 : Range fixed 1082944 128 := verified_hot (by decide +kernel)
private theorem interval1083072 : Range fixed 1083072 128 := verified_hot (by decide +kernel)
private theorem interval1083200 : Range fixed 1083200 128 := verified_hot (by decide +kernel)
private theorem interval1083328 : Range fixed 1083328 128 := verified_hot (by decide +kernel)
private theorem interval1083456 : Range fixed 1083456 128 := verified_hot (by decide +kernel)
private theorem interval1083584 : Range fixed 1083584 128 := verified_hot (by decide +kernel)

theorem page1055 : Range fixed 1082688 1024 :=
  (((interval1082688.append interval1082816).append (interval1082944.append interval1083072)).append ((interval1083200.append interval1083328).append (interval1083456.append interval1083584)))

end Sic4.Anchor.Replay.GraphTrace
