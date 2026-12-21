import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 20801 through 21824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval20800 : Range fixed 20800 128 := verified_hot (by decide +kernel)
private theorem interval20928 : Range fixed 20928 128 := verified_hot (by decide +kernel)
private theorem interval21056 : Range fixed 21056 128 := verified_hot (by decide +kernel)
private theorem interval21184 : Range fixed 21184 128 := verified_hot (by decide +kernel)
private theorem interval21312 : Range fixed 21312 128 := verified_hot (by decide +kernel)
private theorem interval21440 : Range fixed 21440 128 := verified_hot (by decide +kernel)
private theorem interval21568 : Range fixed 21568 128 := verified_hot (by decide +kernel)
private theorem interval21696 : Range fixed 21696 128 := verified_hot (by decide +kernel)

theorem page18 : Range fixed 20800 1024 :=
  (((interval20800.append interval20928).append (interval21056.append interval21184)).append ((interval21312.append interval21440).append (interval21568.append interval21696)))

end Sic4.Anchor.Replay.GraphTrace
