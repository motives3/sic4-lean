import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 827713 through 828736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval827712 : Range fixed 827712 128 := verified_hot (by decide +kernel)
private theorem interval827840 : Range fixed 827840 128 := verified_hot (by decide +kernel)
private theorem interval827968 : Range fixed 827968 128 := verified_hot (by decide +kernel)
private theorem interval828096 : Range fixed 828096 128 := verified_hot (by decide +kernel)
private theorem interval828224 : Range fixed 828224 128 := verified_hot (by decide +kernel)
private theorem interval828352 : Range fixed 828352 128 := verified_hot (by decide +kernel)
private theorem interval828480 : Range fixed 828480 128 := verified_hot (by decide +kernel)
private theorem interval828608 : Range fixed 828608 128 := verified_hot (by decide +kernel)

theorem page806 : Range fixed 827712 1024 :=
  (((interval827712.append interval827840).append (interval827968.append interval828096)).append ((interval828224.append interval828352).append (interval828480.append interval828608)))

end Sic4.Anchor.Replay.GraphTrace
