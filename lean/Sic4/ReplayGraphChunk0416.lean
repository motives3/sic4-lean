import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 428353 through 429376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval428352 : Range fixed 428352 128 := verified_hot (by decide +kernel)
private theorem interval428480 : Range fixed 428480 128 := verified_hot (by decide +kernel)
private theorem interval428608 : Range fixed 428608 128 := verified_hot (by decide +kernel)
private theorem interval428736 : Range fixed 428736 128 := verified_hot (by decide +kernel)
private theorem interval428864 : Range fixed 428864 128 := verified_hot (by decide +kernel)
private theorem interval428992 : Range fixed 428992 128 := verified_hot (by decide +kernel)
private theorem interval429120 : Range fixed 429120 128 := verified_hot (by decide +kernel)
private theorem interval429248 : Range fixed 429248 128 := verified_hot (by decide +kernel)

theorem page416 : Range fixed 428352 1024 :=
  (((interval428352.append interval428480).append (interval428608.append interval428736)).append ((interval428864.append interval428992).append (interval429120.append interval429248)))

end Sic4.Anchor.Replay.GraphTrace
