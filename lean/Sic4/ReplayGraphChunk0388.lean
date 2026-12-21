import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 399681 through 400704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval399680 : Range fixed 399680 128 := verified_hot (by decide +kernel)
private theorem interval399808 : Range fixed 399808 128 := verified_hot (by decide +kernel)
private theorem interval399936 : Range fixed 399936 128 := verified_hot (by decide +kernel)
private theorem interval400064 : Range fixed 400064 128 := verified_hot (by decide +kernel)
private theorem interval400192 : Range fixed 400192 128 := verified_hot (by decide +kernel)
private theorem interval400320 : Range fixed 400320 128 := verified_hot (by decide +kernel)
private theorem interval400448 : Range fixed 400448 128 := verified_hot (by decide +kernel)
private theorem interval400576 : Range fixed 400576 128 := verified_hot (by decide +kernel)

theorem page388 : Range fixed 399680 1024 :=
  (((interval399680.append interval399808).append (interval399936.append interval400064)).append ((interval400192.append interval400320).append (interval400448.append interval400576)))

end Sic4.Anchor.Replay.GraphTrace
