import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 320833 through 321856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval320832 : Range fixed 320832 128 := verified_hot (by decide +kernel)
private theorem interval320960 : Range fixed 320960 128 := verified_hot (by decide +kernel)
private theorem interval321088 : Range fixed 321088 128 := verified_hot (by decide +kernel)
private theorem interval321216 : Range fixed 321216 128 := verified_hot (by decide +kernel)
private theorem interval321344 : Range fixed 321344 128 := verified_hot (by decide +kernel)
private theorem interval321472 : Range fixed 321472 128 := verified_hot (by decide +kernel)
private theorem interval321600 : Range fixed 321600 128 := verified_hot (by decide +kernel)
private theorem interval321728 : Range fixed 321728 128 := verified_hot (by decide +kernel)

theorem page311 : Range fixed 320832 1024 :=
  (((interval320832.append interval320960).append (interval321088.append interval321216)).append ((interval321344.append interval321472).append (interval321600.append interval321728)))

end Sic4.Anchor.Replay.GraphTrace
