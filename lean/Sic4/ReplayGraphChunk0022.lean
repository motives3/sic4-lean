import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 24897 through 25920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval24896 : Range fixed 24896 128 := verified_hot (by decide +kernel)
private theorem interval25024 : Range fixed 25024 128 := verified_hot (by decide +kernel)
private theorem interval25152 : Range fixed 25152 128 := verified_hot (by decide +kernel)
private theorem interval25280 : Range fixed 25280 128 := verified_hot (by decide +kernel)
private theorem interval25408 : Range fixed 25408 128 := verified_hot (by decide +kernel)
private theorem interval25536 : Range fixed 25536 128 := verified_hot (by decide +kernel)
private theorem interval25664 : Range fixed 25664 128 := verified_hot (by decide +kernel)
private theorem interval25792 : Range fixed 25792 128 := verified_hot (by decide +kernel)

theorem page22 : Range fixed 24896 1024 :=
  (((interval24896.append interval25024).append (interval25152.append interval25280)).append ((interval25408.append interval25536).append (interval25664.append interval25792)))

end Sic4.Anchor.Replay.GraphTrace
