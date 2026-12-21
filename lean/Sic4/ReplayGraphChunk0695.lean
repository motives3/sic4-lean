import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 714049 through 715072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval714048 : Range fixed 714048 128 := verified_hot (by decide +kernel)
private theorem interval714176 : Range fixed 714176 128 := verified_hot (by decide +kernel)
private theorem interval714304 : Range fixed 714304 128 := verified_hot (by decide +kernel)
private theorem interval714432 : Range fixed 714432 128 := verified_hot (by decide +kernel)
private theorem interval714560 : Range fixed 714560 128 := verified_hot (by decide +kernel)
private theorem interval714688 : Range fixed 714688 128 := verified_hot (by decide +kernel)
private theorem interval714816 : Range fixed 714816 128 := verified_hot (by decide +kernel)
private theorem interval714944 : Range fixed 714944 128 := verified_hot (by decide +kernel)

theorem page695 : Range fixed 714048 1024 :=
  (((interval714048.append interval714176).append (interval714304.append interval714432)).append ((interval714560.append interval714688).append (interval714816.append interval714944)))

end Sic4.Anchor.Replay.GraphTrace
