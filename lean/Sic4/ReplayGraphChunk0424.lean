import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 436545 through 437568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval436544 : Range fixed 436544 128 := verified_hot (by decide +kernel)
private theorem interval436672 : Range fixed 436672 128 := verified_hot (by decide +kernel)
private theorem interval436800 : Range fixed 436800 128 := verified_hot (by decide +kernel)
private theorem interval436928 : Range fixed 436928 128 := verified_hot (by decide +kernel)
private theorem interval437056 : Range fixed 437056 128 := verified_hot (by decide +kernel)
private theorem interval437184 : Range fixed 437184 128 := verified_hot (by decide +kernel)
private theorem interval437312 : Range fixed 437312 128 := verified_hot (by decide +kernel)
private theorem interval437440 : Range fixed 437440 128 := verified_hot (by decide +kernel)

theorem page424 : Range fixed 436544 1024 :=
  (((interval436544.append interval436672).append (interval436800.append interval436928)).append ((interval437056.append interval437184).append (interval437312.append interval437440)))

end Sic4.Anchor.Replay.GraphTrace
