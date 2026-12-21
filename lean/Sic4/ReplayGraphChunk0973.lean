import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 998721 through 999744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval998720 : Range fixed 998720 128 := verified_hot (by decide +kernel)
private theorem interval998848 : Range fixed 998848 128 := verified_hot (by decide +kernel)
private theorem interval998976 : Range fixed 998976 128 := verified_hot (by decide +kernel)
private theorem interval999104 : Range fixed 999104 128 := verified_hot (by decide +kernel)
private theorem interval999232 : Range fixed 999232 128 := verified_hot (by decide +kernel)
private theorem interval999360 : Range fixed 999360 128 := verified_hot (by decide +kernel)
private theorem interval999488 : Range fixed 999488 128 := verified_hot (by decide +kernel)
private theorem interval999616 : Range fixed 999616 128 := verified_hot (by decide +kernel)

theorem page973 : Range fixed 998720 1024 :=
  (((interval998720.append interval998848).append (interval998976.append interval999104)).append ((interval999232.append interval999360).append (interval999488.append interval999616)))

end Sic4.Anchor.Replay.GraphTrace
