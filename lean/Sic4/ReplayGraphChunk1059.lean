import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1086785 through 1087808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1086784 : Range fixed 1086784 128 := verified_hot (by decide +kernel)
private theorem interval1086912 : Range fixed 1086912 128 := verified_hot (by decide +kernel)
private theorem interval1087040 : Range fixed 1087040 128 := verified_hot (by decide +kernel)
private theorem interval1087168 : Range fixed 1087168 128 := verified_hot (by decide +kernel)
private theorem interval1087296 : Range fixed 1087296 128 := verified_hot (by decide +kernel)
private theorem interval1087424 : Range fixed 1087424 128 := verified_hot (by decide +kernel)
private theorem interval1087552 : Range fixed 1087552 128 := verified_hot (by decide +kernel)
private theorem interval1087680 : Range fixed 1087680 128 := verified_hot (by decide +kernel)

theorem page1059 : Range fixed 1086784 1024 :=
  (((interval1086784.append interval1086912).append (interval1087040.append interval1087168)).append ((interval1087296.append interval1087424).append (interval1087552.append interval1087680)))

end Sic4.Anchor.Replay.GraphTrace
