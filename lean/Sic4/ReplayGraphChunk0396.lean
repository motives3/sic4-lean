import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 407873 through 408896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval407872 : Range fixed 407872 128 := verified_hot (by decide +kernel)
private theorem interval408000 : Range fixed 408000 128 := verified_hot (by decide +kernel)
private theorem interval408128 : Range fixed 408128 128 := verified_hot (by decide +kernel)
private theorem interval408256 : Range fixed 408256 128 := verified_hot (by decide +kernel)
private theorem interval408384 : Range fixed 408384 128 := verified_hot (by decide +kernel)
private theorem interval408512 : Range fixed 408512 128 := verified_hot (by decide +kernel)
private theorem interval408640 : Range fixed 408640 128 := verified_hot (by decide +kernel)
private theorem interval408768 : Range fixed 408768 128 := verified_hot (by decide +kernel)

theorem page396 : Range fixed 407872 1024 :=
  (((interval407872.append interval408000).append (interval408128.append interval408256)).append ((interval408384.append interval408512).append (interval408640.append interval408768)))

end Sic4.Anchor.Replay.GraphTrace
