import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 812353 through 813376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval812352 : Range fixed 812352 128 := verified_hot (by decide +kernel)
private theorem interval812480 : Range fixed 812480 128 := verified_hot (by decide +kernel)
private theorem interval812608 : Range fixed 812608 128 := verified_hot (by decide +kernel)
private theorem interval812736 : Range fixed 812736 128 := verified_hot (by decide +kernel)
private theorem interval812864 : Range fixed 812864 128 := verified_hot (by decide +kernel)
private theorem interval812992 : Range fixed 812992 128 := verified_hot (by decide +kernel)
private theorem interval813120 : Range fixed 813120 128 := verified_hot (by decide +kernel)
private theorem interval813248 : Range fixed 813248 128 := verified_hot (by decide +kernel)

theorem page791 : Range fixed 812352 1024 :=
  (((interval812352.append interval812480).append (interval812608.append interval812736)).append ((interval812864.append interval812992).append (interval813120.append interval813248)))

end Sic4.Anchor.Replay.GraphTrace
