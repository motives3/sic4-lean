import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 487745 through 488768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval487744 : Range fixed 487744 128 := verified_hot (by decide +kernel)
private theorem interval487872 : Range fixed 487872 128 := verified_hot (by decide +kernel)
private theorem interval488000 : Range fixed 488000 128 := verified_hot (by decide +kernel)
private theorem interval488128 : Range fixed 488128 128 := verified_hot (by decide +kernel)
private theorem interval488256 : Range fixed 488256 128 := verified_hot (by decide +kernel)
private theorem interval488384 : Range fixed 488384 128 := verified_hot (by decide +kernel)
private theorem interval488512 : Range fixed 488512 128 := verified_hot (by decide +kernel)
private theorem interval488640 : Range fixed 488640 128 := verified_hot (by decide +kernel)

theorem page474 : Range fixed 487744 1024 :=
  (((interval487744.append interval487872).append (interval488000.append interval488128)).append ((interval488256.append interval488384).append (interval488512.append interval488640)))

end Sic4.Anchor.Replay.GraphTrace
