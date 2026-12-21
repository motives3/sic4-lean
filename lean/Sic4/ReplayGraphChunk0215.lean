import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 222529 through 223552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval222528 : Range fixed 222528 128 := verified_hot (by decide +kernel)
private theorem interval222656 : Range fixed 222656 128 := verified_hot (by decide +kernel)
private theorem interval222784 : Range fixed 222784 128 := verified_hot (by decide +kernel)
private theorem interval222912 : Range fixed 222912 128 := verified_hot (by decide +kernel)
private theorem interval223040 : Range fixed 223040 128 := verified_hot (by decide +kernel)
private theorem interval223168 : Range fixed 223168 128 := verified_hot (by decide +kernel)
private theorem interval223296 : Range fixed 223296 128 := verified_hot (by decide +kernel)
private theorem interval223424 : Range fixed 223424 128 := verified_hot (by decide +kernel)

theorem page215 : Range fixed 222528 1024 :=
  (((interval222528.append interval222656).append (interval222784.append interval222912)).append ((interval223040.append interval223168).append (interval223296.append interval223424)))

end Sic4.Anchor.Replay.GraphTrace
