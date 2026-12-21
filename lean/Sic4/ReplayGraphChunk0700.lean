import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 719169 through 720192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval719168 : Range fixed 719168 128 := verified_hot (by decide +kernel)
private theorem interval719296 : Range fixed 719296 128 := verified_hot (by decide +kernel)
private theorem interval719424 : Range fixed 719424 128 := verified_hot (by decide +kernel)
private theorem interval719552 : Range fixed 719552 128 := verified_hot (by decide +kernel)
private theorem interval719680 : Range fixed 719680 128 := verified_hot (by decide +kernel)
private theorem interval719808 : Range fixed 719808 128 := verified_hot (by decide +kernel)
private theorem interval719936 : Range fixed 719936 128 := verified_hot (by decide +kernel)
private theorem interval720064 : Range fixed 720064 128 := verified_hot (by decide +kernel)

theorem page700 : Range fixed 719168 1024 :=
  (((interval719168.append interval719296).append (interval719424.append interval719552)).append ((interval719680.append interval719808).append (interval719936.append interval720064)))

end Sic4.Anchor.Replay.GraphTrace
