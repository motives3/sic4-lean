import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 262465 through 263488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval262464 : Range fixed 262464 128 := verified_hot (by decide +kernel)
private theorem interval262592 : Range fixed 262592 128 := verified_hot (by decide +kernel)
private theorem interval262720 : Range fixed 262720 128 := verified_hot (by decide +kernel)
private theorem interval262848 : Range fixed 262848 128 := verified_hot (by decide +kernel)
private theorem interval262976 : Range fixed 262976 128 := verified_hot (by decide +kernel)
private theorem interval263104 : Range fixed 263104 128 := verified_hot (by decide +kernel)
private theorem interval263232 : Range fixed 263232 128 := verified_hot (by decide +kernel)
private theorem interval263360 : Range fixed 263360 128 := verified_hot (by decide +kernel)

theorem page254 : Range fixed 262464 1024 :=
  (((interval262464.append interval262592).append (interval262720.append interval262848)).append ((interval262976.append interval263104).append (interval263232.append interval263360)))

end Sic4.Anchor.Replay.GraphTrace
