import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 483649 through 484672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval483648 : Range fixed 483648 128 := verified_hot (by decide +kernel)
private theorem interval483776 : Range fixed 483776 128 := verified_hot (by decide +kernel)
private theorem interval483904 : Range fixed 483904 128 := verified_hot (by decide +kernel)
private theorem interval484032 : Range fixed 484032 128 := verified_hot (by decide +kernel)
private theorem interval484160 : Range fixed 484160 128 := verified_hot (by decide +kernel)
private theorem interval484288 : Range fixed 484288 128 := verified_hot (by decide +kernel)
private theorem interval484416 : Range fixed 484416 128 := verified_hot (by decide +kernel)
private theorem interval484544 : Range fixed 484544 128 := verified_hot (by decide +kernel)

theorem page470 : Range fixed 483648 1024 :=
  (((interval483648.append interval483776).append (interval483904.append interval484032)).append ((interval484160.append interval484288).append (interval484416.append interval484544)))

end Sic4.Anchor.Replay.GraphTrace
