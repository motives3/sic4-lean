import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 46401 through 47424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval46400 : Range fixed 46400 128 := verified_hot (by decide +kernel)
private theorem interval46528 : Range fixed 46528 128 := verified_hot (by decide +kernel)
private theorem interval46656 : Range fixed 46656 128 := verified_hot (by decide +kernel)
private theorem interval46784 : Range fixed 46784 128 := verified_hot (by decide +kernel)
private theorem interval46912 : Range fixed 46912 128 := verified_hot (by decide +kernel)
private theorem interval47040 : Range fixed 47040 128 := verified_hot (by decide +kernel)
private theorem interval47168 : Range fixed 47168 128 := verified_hot (by decide +kernel)
private theorem interval47296 : Range fixed 47296 128 := verified_hot (by decide +kernel)

theorem page43 : Range fixed 46400 1024 :=
  (((interval46400.append interval46528).append (interval46656.append interval46784)).append ((interval46912.append interval47040).append (interval47168.append interval47296)))

end Sic4.Anchor.Replay.GraphTrace
