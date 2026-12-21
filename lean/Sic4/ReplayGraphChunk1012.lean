import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1038657 through 1039680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1038656 : Range fixed 1038656 128 := verified_hot (by decide +kernel)
private theorem interval1038784 : Range fixed 1038784 128 := verified_hot (by decide +kernel)
private theorem interval1038912 : Range fixed 1038912 128 := verified_hot (by decide +kernel)
private theorem interval1039040 : Range fixed 1039040 128 := verified_hot (by decide +kernel)
private theorem interval1039168 : Range fixed 1039168 128 := verified_hot (by decide +kernel)
private theorem interval1039296 : Range fixed 1039296 128 := verified_hot (by decide +kernel)
private theorem interval1039424 : Range fixed 1039424 128 := verified_hot (by decide +kernel)
private theorem interval1039552 : Range fixed 1039552 128 := verified_hot (by decide +kernel)

theorem page1012 : Range fixed 1038656 1024 :=
  (((interval1038656.append interval1038784).append (interval1038912.append interval1039040)).append ((interval1039168.append interval1039296).append (interval1039424.append interval1039552)))

end Sic4.Anchor.Replay.GraphTrace
