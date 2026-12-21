import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 782657 through 783680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval782656 : Range fixed 782656 128 := verified_hot (by decide +kernel)
private theorem interval782784 : Range fixed 782784 128 := verified_hot (by decide +kernel)
private theorem interval782912 : Range fixed 782912 128 := verified_hot (by decide +kernel)
private theorem interval783040 : Range fixed 783040 128 := verified_hot (by decide +kernel)
private theorem interval783168 : Range fixed 783168 128 := verified_hot (by decide +kernel)
private theorem interval783296 : Range fixed 783296 128 := verified_hot (by decide +kernel)
private theorem interval783424 : Range fixed 783424 128 := verified_hot (by decide +kernel)
private theorem interval783552 : Range fixed 783552 128 := verified_hot (by decide +kernel)

theorem page762 : Range fixed 782656 1024 :=
  (((interval782656.append interval782784).append (interval782912.append interval783040)).append ((interval783168.append interval783296).append (interval783424.append interval783552)))

end Sic4.Anchor.Replay.GraphTrace
