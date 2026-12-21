import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 975169 through 976192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval975168 : Range fixed 975168 128 := verified_hot (by decide +kernel)
private theorem interval975296 : Range fixed 975296 128 := verified_hot (by decide +kernel)
private theorem interval975424 : Range fixed 975424 128 := verified_hot (by decide +kernel)
private theorem interval975552 : Range fixed 975552 128 := verified_hot (by decide +kernel)
private theorem interval975680 : Range fixed 975680 128 := verified_hot (by decide +kernel)
private theorem interval975808 : Range fixed 975808 128 := verified_hot (by decide +kernel)
private theorem interval975936 : Range fixed 975936 128 := verified_hot (by decide +kernel)
private theorem interval976064 : Range fixed 976064 128 := verified_hot (by decide +kernel)

theorem page950 : Range fixed 975168 1024 :=
  (((interval975168.append interval975296).append (interval975424.append interval975552)).append ((interval975680.append interval975808).append (interval975936.append interval976064)))

end Sic4.Anchor.Replay.GraphTrace
