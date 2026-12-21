import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 206145 through 207168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval206144 : Range fixed 206144 128 := verified_hot (by decide +kernel)
private theorem interval206272 : Range fixed 206272 128 := verified_hot (by decide +kernel)
private theorem interval206400 : Range fixed 206400 128 := verified_hot (by decide +kernel)
private theorem interval206528 : Range fixed 206528 128 := verified_hot (by decide +kernel)
private theorem interval206656 : Range fixed 206656 128 := verified_hot (by decide +kernel)
private theorem interval206784 : Range fixed 206784 128 := verified_hot (by decide +kernel)
private theorem interval206912 : Range fixed 206912 128 := verified_hot (by decide +kernel)
private theorem interval207040 : Range fixed 207040 128 := verified_hot (by decide +kernel)

theorem page199 : Range fixed 206144 1024 :=
  (((interval206144.append interval206272).append (interval206400.append interval206528)).append ((interval206656.append interval206784).append (interval206912.append interval207040)))

end Sic4.Anchor.Replay.GraphTrace
