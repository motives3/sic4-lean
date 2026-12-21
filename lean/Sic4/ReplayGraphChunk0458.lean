import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 471361 through 472384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval471360 : Range fixed 471360 128 := verified_hot (by decide +kernel)
private theorem interval471488 : Range fixed 471488 128 := verified_hot (by decide +kernel)
private theorem interval471616 : Range fixed 471616 128 := verified_hot (by decide +kernel)
private theorem interval471744 : Range fixed 471744 128 := verified_hot (by decide +kernel)
private theorem interval471872 : Range fixed 471872 128 := verified_hot (by decide +kernel)
private theorem interval472000 : Range fixed 472000 128 := verified_hot (by decide +kernel)
private theorem interval472128 : Range fixed 472128 128 := verified_hot (by decide +kernel)
private theorem interval472256 : Range fixed 472256 128 := verified_hot (by decide +kernel)

theorem page458 : Range fixed 471360 1024 :=
  (((interval471360.append interval471488).append (interval471616.append interval471744)).append ((interval471872.append interval472000).append (interval472128.append interval472256)))

end Sic4.Anchor.Replay.GraphTrace
