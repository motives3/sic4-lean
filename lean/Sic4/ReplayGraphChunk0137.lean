import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 142657 through 143680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval142656 : Range fixed 142656 128 := verified_hot (by decide +kernel)
private theorem interval142784 : Range fixed 142784 128 := verified_hot (by decide +kernel)
private theorem interval142912 : Range fixed 142912 128 := verified_hot (by decide +kernel)
private theorem interval143040 : Range fixed 143040 128 := verified_hot (by decide +kernel)
private theorem interval143168 : Range fixed 143168 128 := verified_hot (by decide +kernel)
private theorem interval143296 : Range fixed 143296 128 := verified_hot (by decide +kernel)
private theorem interval143424 : Range fixed 143424 128 := verified_hot (by decide +kernel)
private theorem interval143552 : Range fixed 143552 128 := verified_hot (by decide +kernel)

theorem page137 : Range fixed 142656 1024 :=
  (((interval142656.append interval142784).append (interval142912.append interval143040)).append ((interval143168.append interval143296).append (interval143424.append interval143552)))

end Sic4.Anchor.Replay.GraphTrace
