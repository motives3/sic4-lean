import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 463169 through 464192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval463168 : Range fixed 463168 128 := verified_hot (by decide +kernel)
private theorem interval463296 : Range fixed 463296 128 := verified_hot (by decide +kernel)
private theorem interval463424 : Range fixed 463424 128 := verified_hot (by decide +kernel)
private theorem interval463552 : Range fixed 463552 128 := verified_hot (by decide +kernel)
private theorem interval463680 : Range fixed 463680 128 := verified_hot (by decide +kernel)
private theorem interval463808 : Range fixed 463808 128 := verified_hot (by decide +kernel)
private theorem interval463936 : Range fixed 463936 128 := verified_hot (by decide +kernel)
private theorem interval464064 : Range fixed 464064 128 := verified_hot (by decide +kernel)

theorem page450 : Range fixed 463168 1024 :=
  (((interval463168.append interval463296).append (interval463424.append interval463552)).append ((interval463680.append interval463808).append (interval463936.append interval464064)))

end Sic4.Anchor.Replay.GraphTrace
