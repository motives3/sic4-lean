import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 507201 through 508224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval507200 : Range fixed 507200 128 := verified_hot (by decide +kernel)
private theorem interval507328 : Range fixed 507328 128 := verified_hot (by decide +kernel)
private theorem interval507456 : Range fixed 507456 128 := verified_hot (by decide +kernel)
private theorem interval507584 : Range fixed 507584 128 := verified_hot (by decide +kernel)
private theorem interval507712 : Range fixed 507712 128 := verified_hot (by decide +kernel)
private theorem interval507840 : Range fixed 507840 128 := verified_hot (by decide +kernel)
private theorem interval507968 : Range fixed 507968 128 := verified_hot (by decide +kernel)
private theorem interval508096 : Range fixed 508096 128 := verified_hot (by decide +kernel)

theorem page493 : Range fixed 507200 1024 :=
  (((interval507200.append interval507328).append (interval507456.append interval507584)).append ((interval507712.append interval507840).append (interval507968.append interval508096)))

end Sic4.Anchor.Replay.GraphTrace
