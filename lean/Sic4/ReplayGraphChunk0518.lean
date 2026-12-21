import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 532801 through 533824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval532800 : Range fixed 532800 128 := verified_hot (by decide +kernel)
private theorem interval532928 : Range fixed 532928 128 := verified_hot (by decide +kernel)
private theorem interval533056 : Range fixed 533056 128 := verified_hot (by decide +kernel)
private theorem interval533184 : Range fixed 533184 128 := verified_hot (by decide +kernel)
private theorem interval533312 : Range fixed 533312 128 := verified_hot (by decide +kernel)
private theorem interval533440 : Range fixed 533440 128 := verified_hot (by decide +kernel)
private theorem interval533568 : Range fixed 533568 128 := verified_hot (by decide +kernel)
private theorem interval533696 : Range fixed 533696 128 := verified_hot (by decide +kernel)

theorem page518 : Range fixed 532800 1024 :=
  (((interval532800.append interval532928).append (interval533056.append interval533184)).append ((interval533312.append interval533440).append (interval533568.append interval533696)))

end Sic4.Anchor.Replay.GraphTrace
