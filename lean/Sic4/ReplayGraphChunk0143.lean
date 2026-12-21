import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 148801 through 149824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval148800 : Range fixed 148800 128 := verified_hot (by decide +kernel)
private theorem interval148928 : Range fixed 148928 128 := verified_hot (by decide +kernel)
private theorem interval149056 : Range fixed 149056 128 := verified_hot (by decide +kernel)
private theorem interval149184 : Range fixed 149184 128 := verified_hot (by decide +kernel)
private theorem interval149312 : Range fixed 149312 128 := verified_hot (by decide +kernel)
private theorem interval149440 : Range fixed 149440 128 := verified_hot (by decide +kernel)
private theorem interval149568 : Range fixed 149568 128 := verified_hot (by decide +kernel)
private theorem interval149696 : Range fixed 149696 128 := verified_hot (by decide +kernel)

theorem page143 : Range fixed 148800 1024 :=
  (((interval148800.append interval148928).append (interval149056.append interval149184)).append ((interval149312.append interval149440).append (interval149568.append interval149696)))

end Sic4.Anchor.Replay.GraphTrace
