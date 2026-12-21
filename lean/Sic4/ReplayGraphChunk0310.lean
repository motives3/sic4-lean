import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 319809 through 320832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval319808 : Range fixed 319808 128 := verified_hot (by decide +kernel)
private theorem interval319936 : Range fixed 319936 128 := verified_hot (by decide +kernel)
private theorem interval320064 : Range fixed 320064 128 := verified_hot (by decide +kernel)
private theorem interval320192 : Range fixed 320192 128 := verified_hot (by decide +kernel)
private theorem interval320320 : Range fixed 320320 128 := verified_hot (by decide +kernel)
private theorem interval320448 : Range fixed 320448 128 := verified_hot (by decide +kernel)
private theorem interval320576 : Range fixed 320576 128 := verified_hot (by decide +kernel)
private theorem interval320704 : Range fixed 320704 128 := verified_hot (by decide +kernel)

theorem page310 : Range fixed 319808 1024 :=
  (((interval319808.append interval319936).append (interval320064.append interval320192)).append ((interval320320.append interval320448).append (interval320576.append interval320704)))

end Sic4.Anchor.Replay.GraphTrace
