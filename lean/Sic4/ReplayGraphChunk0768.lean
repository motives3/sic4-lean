import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 788801 through 789824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval788800 : Range fixed 788800 128 := verified_hot (by decide +kernel)
private theorem interval788928 : Range fixed 788928 128 := verified_hot (by decide +kernel)
private theorem interval789056 : Range fixed 789056 128 := verified_hot (by decide +kernel)
private theorem interval789184 : Range fixed 789184 128 := verified_hot (by decide +kernel)
private theorem interval789312 : Range fixed 789312 128 := verified_hot (by decide +kernel)
private theorem interval789440 : Range fixed 789440 128 := verified_hot (by decide +kernel)
private theorem interval789568 : Range fixed 789568 128 := verified_hot (by decide +kernel)
private theorem interval789696 : Range fixed 789696 128 := verified_hot (by decide +kernel)

theorem page768 : Range fixed 788800 1024 :=
  (((interval788800.append interval788928).append (interval789056.append interval789184)).append ((interval789312.append interval789440).append (interval789568.append interval789696)))

end Sic4.Anchor.Replay.GraphTrace
