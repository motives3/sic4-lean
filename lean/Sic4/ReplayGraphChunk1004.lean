import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1030465 through 1031488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1030464 : Range fixed 1030464 128 := verified_hot (by decide +kernel)
private theorem interval1030592 : Range fixed 1030592 128 := verified_hot (by decide +kernel)
private theorem interval1030720 : Range fixed 1030720 128 := verified_hot (by decide +kernel)
private theorem interval1030848 : Range fixed 1030848 128 := verified_hot (by decide +kernel)
private theorem interval1030976 : Range fixed 1030976 128 := verified_hot (by decide +kernel)
private theorem interval1031104 : Range fixed 1031104 128 := verified_hot (by decide +kernel)
private theorem interval1031232 : Range fixed 1031232 128 := verified_hot (by decide +kernel)
private theorem interval1031360 : Range fixed 1031360 128 := verified_hot (by decide +kernel)

theorem page1004 : Range fixed 1030464 1024 :=
  (((interval1030464.append interval1030592).append (interval1030720.append interval1030848)).append ((interval1030976.append interval1031104).append (interval1031232.append interval1031360)))

end Sic4.Anchor.Replay.GraphTrace
