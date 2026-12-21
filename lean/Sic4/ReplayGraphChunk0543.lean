import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 558401 through 559424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval558400 : Range fixed 558400 128 := verified_hot (by decide +kernel)
private theorem interval558528 : Range fixed 558528 128 := verified_hot (by decide +kernel)
private theorem interval558656 : Range fixed 558656 128 := verified_hot (by decide +kernel)
private theorem interval558784 : Range fixed 558784 128 := verified_hot (by decide +kernel)
private theorem interval558912 : Range fixed 558912 128 := verified_hot (by decide +kernel)
private theorem interval559040 : Range fixed 559040 128 := verified_hot (by decide +kernel)
private theorem interval559168 : Range fixed 559168 128 := verified_hot (by decide +kernel)
private theorem interval559296 : Range fixed 559296 128 := verified_hot (by decide +kernel)

theorem page543 : Range fixed 558400 1024 :=
  (((interval558400.append interval558528).append (interval558656.append interval558784)).append ((interval558912.append interval559040).append (interval559168.append interval559296)))

end Sic4.Anchor.Replay.GraphTrace
