import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 212289 through 213312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval212288 : Range fixed 212288 128 := verified_hot (by decide +kernel)
private theorem interval212416 : Range fixed 212416 128 := verified_hot (by decide +kernel)
private theorem interval212544 : Range fixed 212544 128 := verified_hot (by decide +kernel)
private theorem interval212672 : Range fixed 212672 128 := verified_hot (by decide +kernel)
private theorem interval212800 : Range fixed 212800 128 := verified_hot (by decide +kernel)
private theorem interval212928 : Range fixed 212928 128 := verified_hot (by decide +kernel)
private theorem interval213056 : Range fixed 213056 128 := verified_hot (by decide +kernel)
private theorem interval213184 : Range fixed 213184 128 := verified_hot (by decide +kernel)

theorem page205 : Range fixed 212288 1024 :=
  (((interval212288.append interval212416).append (interval212544.append interval212672)).append ((interval212800.append interval212928).append (interval213056.append interval213184)))

end Sic4.Anchor.Replay.GraphTrace
