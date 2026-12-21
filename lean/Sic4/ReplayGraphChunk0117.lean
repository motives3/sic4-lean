import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 122177 through 123200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval122176 : Range fixed 122176 128 := verified_hot (by decide +kernel)
private theorem interval122304 : Range fixed 122304 128 := verified_hot (by decide +kernel)
private theorem interval122432 : Range fixed 122432 128 := verified_hot (by decide +kernel)
private theorem interval122560 : Range fixed 122560 128 := verified_hot (by decide +kernel)
private theorem interval122688 : Range fixed 122688 128 := verified_hot (by decide +kernel)
private theorem interval122816 : Range fixed 122816 128 := verified_hot (by decide +kernel)
private theorem interval122944 : Range fixed 122944 128 := verified_hot (by decide +kernel)
private theorem interval123072 : Range fixed 123072 128 := verified_hot (by decide +kernel)

theorem page117 : Range fixed 122176 1024 :=
  (((interval122176.append interval122304).append (interval122432.append interval122560)).append ((interval122688.append interval122816).append (interval122944.append interval123072)))

end Sic4.Anchor.Replay.GraphTrace
