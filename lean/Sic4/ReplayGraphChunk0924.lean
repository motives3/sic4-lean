import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 948545 through 949568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval948544 : Range fixed 948544 128 := verified_hot (by decide +kernel)
private theorem interval948672 : Range fixed 948672 128 := verified_hot (by decide +kernel)
private theorem interval948800 : Range fixed 948800 128 := verified_hot (by decide +kernel)
private theorem interval948928 : Range fixed 948928 128 := verified_hot (by decide +kernel)
private theorem interval949056 : Range fixed 949056 128 := verified_hot (by decide +kernel)
private theorem interval949184 : Range fixed 949184 128 := verified_hot (by decide +kernel)
private theorem interval949312 : Range fixed 949312 128 := verified_hot (by decide +kernel)
private theorem interval949440 : Range fixed 949440 128 := verified_hot (by decide +kernel)

theorem page924 : Range fixed 948544 1024 :=
  (((interval948544.append interval948672).append (interval948800.append interval948928)).append ((interval949056.append interval949184).append (interval949312.append interval949440)))

end Sic4.Anchor.Replay.GraphTrace
