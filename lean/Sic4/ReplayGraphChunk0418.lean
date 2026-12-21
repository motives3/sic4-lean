import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 430401 through 431424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval430400 : Range fixed 430400 128 := verified_hot (by decide +kernel)
private theorem interval430528 : Range fixed 430528 128 := verified_hot (by decide +kernel)
private theorem interval430656 : Range fixed 430656 128 := verified_hot (by decide +kernel)
private theorem interval430784 : Range fixed 430784 128 := verified_hot (by decide +kernel)
private theorem interval430912 : Range fixed 430912 128 := verified_hot (by decide +kernel)
private theorem interval431040 : Range fixed 431040 128 := verified_hot (by decide +kernel)
private theorem interval431168 : Range fixed 431168 128 := verified_hot (by decide +kernel)
private theorem interval431296 : Range fixed 431296 128 := verified_hot (by decide +kernel)

theorem page418 : Range fixed 430400 1024 :=
  (((interval430400.append interval430528).append (interval430656.append interval430784)).append ((interval430912.append interval431040).append (interval431168.append interval431296)))

end Sic4.Anchor.Replay.GraphTrace
