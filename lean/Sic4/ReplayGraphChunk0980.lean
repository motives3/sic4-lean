import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1005889 through 1006912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1005888 : Range fixed 1005888 128 := verified_hot (by decide +kernel)
private theorem interval1006016 : Range fixed 1006016 128 := verified_hot (by decide +kernel)
private theorem interval1006144 : Range fixed 1006144 128 := verified_hot (by decide +kernel)
private theorem interval1006272 : Range fixed 1006272 128 := verified_hot (by decide +kernel)
private theorem interval1006400 : Range fixed 1006400 128 := verified_hot (by decide +kernel)
private theorem interval1006528 : Range fixed 1006528 128 := verified_hot (by decide +kernel)
private theorem interval1006656 : Range fixed 1006656 128 := verified_hot (by decide +kernel)
private theorem interval1006784 : Range fixed 1006784 128 := verified_hot (by decide +kernel)

theorem page980 : Range fixed 1005888 1024 :=
  (((interval1005888.append interval1006016).append (interval1006144.append interval1006272)).append ((interval1006400.append interval1006528).append (interval1006656.append interval1006784)))

end Sic4.Anchor.Replay.GraphTrace
