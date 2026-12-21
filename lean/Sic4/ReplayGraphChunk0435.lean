import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 447809 through 448832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval447808 : Range fixed 447808 128 := verified_hot (by decide +kernel)
private theorem interval447936 : Range fixed 447936 128 := verified_hot (by decide +kernel)
private theorem interval448064 : Range fixed 448064 128 := verified_hot (by decide +kernel)
private theorem interval448192 : Range fixed 448192 128 := verified_hot (by decide +kernel)
private theorem interval448320 : Range fixed 448320 128 := verified_hot (by decide +kernel)
private theorem interval448448 : Range fixed 448448 128 := verified_hot (by decide +kernel)
private theorem interval448576 : Range fixed 448576 128 := verified_hot (by decide +kernel)
private theorem interval448704 : Range fixed 448704 128 := verified_hot (by decide +kernel)

theorem page435 : Range fixed 447808 1024 :=
  (((interval447808.append interval447936).append (interval448064.append interval448192)).append ((interval448320.append interval448448).append (interval448576.append interval448704)))

end Sic4.Anchor.Replay.GraphTrace
