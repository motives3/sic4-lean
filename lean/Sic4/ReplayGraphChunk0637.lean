import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 654657 through 655680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval654656 : Range fixed 654656 128 := verified_hot (by decide +kernel)
private theorem interval654784 : Range fixed 654784 128 := verified_hot (by decide +kernel)
private theorem interval654912 : Range fixed 654912 128 := verified_hot (by decide +kernel)
private theorem interval655040 : Range fixed 655040 128 := verified_hot (by decide +kernel)
private theorem interval655168 : Range fixed 655168 128 := verified_hot (by decide +kernel)
private theorem interval655296 : Range fixed 655296 128 := verified_hot (by decide +kernel)
private theorem interval655424 : Range fixed 655424 128 := verified_hot (by decide +kernel)
private theorem interval655552 : Range fixed 655552 128 := verified_hot (by decide +kernel)

theorem page637 : Range fixed 654656 1024 :=
  (((interval654656.append interval654784).append (interval654912.append interval655040)).append ((interval655168.append interval655296).append (interval655424.append interval655552)))

end Sic4.Anchor.Replay.GraphTrace
