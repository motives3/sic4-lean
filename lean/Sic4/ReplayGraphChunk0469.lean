import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 482625 through 483648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval482624 : Range fixed 482624 128 := verified_hot (by decide +kernel)
private theorem interval482752 : Range fixed 482752 128 := verified_hot (by decide +kernel)
private theorem interval482880 : Range fixed 482880 128 := verified_hot (by decide +kernel)
private theorem interval483008 : Range fixed 483008 128 := verified_hot (by decide +kernel)
private theorem interval483136 : Range fixed 483136 128 := verified_hot (by decide +kernel)
private theorem interval483264 : Range fixed 483264 128 := verified_hot (by decide +kernel)
private theorem interval483392 : Range fixed 483392 128 := verified_hot (by decide +kernel)
private theorem interval483520 : Range fixed 483520 128 := verified_hot (by decide +kernel)

theorem page469 : Range fixed 482624 1024 :=
  (((interval482624.append interval482752).append (interval482880.append interval483008)).append ((interval483136.append interval483264).append (interval483392.append interval483520)))

end Sic4.Anchor.Replay.GraphTrace
