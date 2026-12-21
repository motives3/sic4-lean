import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 828737 through 829760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval828736 : Range fixed 828736 128 := verified_hot (by decide +kernel)
private theorem interval828864 : Range fixed 828864 128 := verified_hot (by decide +kernel)
private theorem interval828992 : Range fixed 828992 128 := verified_hot (by decide +kernel)
private theorem interval829120 : Range fixed 829120 128 := verified_hot (by decide +kernel)
private theorem interval829248 : Range fixed 829248 128 := verified_hot (by decide +kernel)
private theorem interval829376 : Range fixed 829376 128 := verified_hot (by decide +kernel)
private theorem interval829504 : Range fixed 829504 128 := verified_hot (by decide +kernel)
private theorem interval829632 : Range fixed 829632 128 := verified_hot (by decide +kernel)

theorem page807 : Range fixed 828736 1024 :=
  (((interval828736.append interval828864).append (interval828992.append interval829120)).append ((interval829248.append interval829376).append (interval829504.append interval829632)))

end Sic4.Anchor.Replay.GraphTrace
