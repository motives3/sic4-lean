import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 663873 through 664896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval663872 : Range fixed 663872 128 := verified_hot (by decide +kernel)
private theorem interval664000 : Range fixed 664000 128 := verified_hot (by decide +kernel)
private theorem interval664128 : Range fixed 664128 128 := verified_hot (by decide +kernel)
private theorem interval664256 : Range fixed 664256 128 := verified_hot (by decide +kernel)
private theorem interval664384 : Range fixed 664384 128 := verified_hot (by decide +kernel)
private theorem interval664512 : Range fixed 664512 128 := verified_hot (by decide +kernel)
private theorem interval664640 : Range fixed 664640 128 := verified_hot (by decide +kernel)
private theorem interval664768 : Range fixed 664768 128 := verified_hot (by decide +kernel)

theorem page646 : Range fixed 663872 1024 :=
  (((interval663872.append interval664000).append (interval664128.append interval664256)).append ((interval664384.append interval664512).append (interval664640.append interval664768)))

end Sic4.Anchor.Replay.GraphTrace
