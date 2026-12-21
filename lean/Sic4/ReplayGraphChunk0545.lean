import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 560449 through 561472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval560448 : Range fixed 560448 128 := verified_hot (by decide +kernel)
private theorem interval560576 : Range fixed 560576 128 := verified_hot (by decide +kernel)
private theorem interval560704 : Range fixed 560704 128 := verified_hot (by decide +kernel)
private theorem interval560832 : Range fixed 560832 128 := verified_hot (by decide +kernel)
private theorem interval560960 : Range fixed 560960 128 := verified_hot (by decide +kernel)
private theorem interval561088 : Range fixed 561088 128 := verified_hot (by decide +kernel)
private theorem interval561216 : Range fixed 561216 128 := verified_hot (by decide +kernel)
private theorem interval561344 : Range fixed 561344 128 := verified_hot (by decide +kernel)

theorem page545 : Range fixed 560448 1024 :=
  (((interval560448.append interval560576).append (interval560704.append interval560832)).append ((interval560960.append interval561088).append (interval561216.append interval561344)))

end Sic4.Anchor.Replay.GraphTrace
