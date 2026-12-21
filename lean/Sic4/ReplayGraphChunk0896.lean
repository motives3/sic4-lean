import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 919873 through 920896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval919872 : Range fixed 919872 128 := verified_hot (by decide +kernel)
private theorem interval920000 : Range fixed 920000 128 := verified_hot (by decide +kernel)
private theorem interval920128 : Range fixed 920128 128 := verified_hot (by decide +kernel)
private theorem interval920256 : Range fixed 920256 128 := verified_hot (by decide +kernel)
private theorem interval920384 : Range fixed 920384 128 := verified_hot (by decide +kernel)
private theorem interval920512 : Range fixed 920512 128 := verified_hot (by decide +kernel)
private theorem interval920640 : Range fixed 920640 128 := verified_hot (by decide +kernel)
private theorem interval920768 : Range fixed 920768 128 := verified_hot (by decide +kernel)

theorem page896 : Range fixed 919872 1024 :=
  (((interval919872.append interval920000).append (interval920128.append interval920256)).append ((interval920384.append interval920512).append (interval920640.append interval920768)))

end Sic4.Anchor.Replay.GraphTrace
