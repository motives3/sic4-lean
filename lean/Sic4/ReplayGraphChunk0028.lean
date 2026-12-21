import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 31041 through 32064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval31040 : Range fixed 31040 128 := verified_hot (by decide +kernel)
private theorem interval31168 : Range fixed 31168 128 := verified_hot (by decide +kernel)
private theorem interval31296 : Range fixed 31296 128 := verified_hot (by decide +kernel)
private theorem interval31424 : Range fixed 31424 128 := verified_hot (by decide +kernel)
private theorem interval31552 : Range fixed 31552 128 := verified_hot (by decide +kernel)
private theorem interval31680 : Range fixed 31680 128 := verified_hot (by decide +kernel)
private theorem interval31808 : Range fixed 31808 128 := verified_hot (by decide +kernel)
private theorem interval31936 : Range fixed 31936 128 := verified_hot (by decide +kernel)

theorem page28 : Range fixed 31040 1024 :=
  (((interval31040.append interval31168).append (interval31296.append interval31424)).append ((interval31552.append interval31680).append (interval31808.append interval31936)))

end Sic4.Anchor.Replay.GraphTrace
