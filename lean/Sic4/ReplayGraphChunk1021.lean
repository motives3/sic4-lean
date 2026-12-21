import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1047873 through 1048896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1047872 : Range fixed 1047872 128 := verified_hot (by decide +kernel)
private theorem interval1048000 : Range fixed 1048000 128 := verified_hot (by decide +kernel)
private theorem interval1048128 : Range fixed 1048128 128 := verified_hot (by decide +kernel)
private theorem interval1048256 : Range fixed 1048256 128 := verified_hot (by decide +kernel)
private theorem interval1048384 : Range fixed 1048384 128 := verified_hot (by decide +kernel)
private theorem interval1048512 : Range fixed 1048512 128 := verified_hot (by decide +kernel)
private theorem interval1048640 : Range fixed 1048640 128 := verified_hot (by decide +kernel)
private theorem interval1048768 : Range fixed 1048768 128 := verified_hot (by decide +kernel)

theorem page1021 : Range fixed 1047872 1024 :=
  (((interval1047872.append interval1048000).append (interval1048128.append interval1048256)).append ((interval1048384.append interval1048512).append (interval1048640.append interval1048768)))

end Sic4.Anchor.Replay.GraphTrace
