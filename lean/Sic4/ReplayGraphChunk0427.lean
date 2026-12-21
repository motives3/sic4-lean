import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 439617 through 440640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval439616 : Range fixed 439616 128 := verified_hot (by decide +kernel)
private theorem interval439744 : Range fixed 439744 128 := verified_hot (by decide +kernel)
private theorem interval439872 : Range fixed 439872 128 := verified_hot (by decide +kernel)
private theorem interval440000 : Range fixed 440000 128 := verified_hot (by decide +kernel)
private theorem interval440128 : Range fixed 440128 128 := verified_hot (by decide +kernel)
private theorem interval440256 : Range fixed 440256 128 := verified_hot (by decide +kernel)
private theorem interval440384 : Range fixed 440384 128 := verified_hot (by decide +kernel)
private theorem interval440512 : Range fixed 440512 128 := verified_hot (by decide +kernel)

theorem page427 : Range fixed 439616 1024 :=
  (((interval439616.append interval439744).append (interval439872.append interval440000)).append ((interval440128.append interval440256).append (interval440384.append interval440512)))

end Sic4.Anchor.Replay.GraphTrace
