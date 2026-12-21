import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1004865 through 1005888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1004864 : Range fixed 1004864 128 := verified_hot (by decide +kernel)
private theorem interval1004992 : Range fixed 1004992 128 := verified_hot (by decide +kernel)
private theorem interval1005120 : Range fixed 1005120 128 := verified_hot (by decide +kernel)
private theorem interval1005248 : Range fixed 1005248 128 := verified_hot (by decide +kernel)
private theorem interval1005376 : Range fixed 1005376 128 := verified_hot (by decide +kernel)
private theorem interval1005504 : Range fixed 1005504 128 := verified_hot (by decide +kernel)
private theorem interval1005632 : Range fixed 1005632 128 := verified_hot (by decide +kernel)
private theorem interval1005760 : Range fixed 1005760 128 := verified_hot (by decide +kernel)

theorem page979 : Range fixed 1004864 1024 :=
  (((interval1004864.append interval1004992).append (interval1005120.append interval1005248)).append ((interval1005376.append interval1005504).append (interval1005632.append interval1005760)))

end Sic4.Anchor.Replay.GraphTrace
