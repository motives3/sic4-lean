import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 79169 through 80192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval79168 : Range fixed 79168 128 := verified_hot (by decide +kernel)
private theorem interval79296 : Range fixed 79296 128 := verified_hot (by decide +kernel)
private theorem interval79424 : Range fixed 79424 128 := verified_hot (by decide +kernel)
private theorem interval79552 : Range fixed 79552 128 := verified_hot (by decide +kernel)
private theorem interval79680 : Range fixed 79680 128 := verified_hot (by decide +kernel)
private theorem interval79808 : Range fixed 79808 128 := verified_hot (by decide +kernel)
private theorem interval79936 : Range fixed 79936 128 := verified_hot (by decide +kernel)
private theorem interval80064 : Range fixed 80064 128 := verified_hot (by decide +kernel)

theorem page75 : Range fixed 79168 1024 :=
  (((interval79168.append interval79296).append (interval79424.append interval79552)).append ((interval79680.append interval79808).append (interval79936.append interval80064)))

end Sic4.Anchor.Replay.GraphTrace
