import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 373057 through 374080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval373056 : Range fixed 373056 128 := verified_hot (by decide +kernel)
private theorem interval373184 : Range fixed 373184 128 := verified_hot (by decide +kernel)
private theorem interval373312 : Range fixed 373312 128 := verified_hot (by decide +kernel)
private theorem interval373440 : Range fixed 373440 128 := verified_hot (by decide +kernel)
private theorem interval373568 : Range fixed 373568 128 := verified_hot (by decide +kernel)
private theorem interval373696 : Range fixed 373696 128 := verified_hot (by decide +kernel)
private theorem interval373824 : Range fixed 373824 128 := verified_hot (by decide +kernel)
private theorem interval373952 : Range fixed 373952 128 := verified_hot (by decide +kernel)

theorem page362 : Range fixed 373056 1024 :=
  (((interval373056.append interval373184).append (interval373312.append interval373440)).append ((interval373568.append interval373696).append (interval373824.append interval373952)))

end Sic4.Anchor.Replay.GraphTrace
