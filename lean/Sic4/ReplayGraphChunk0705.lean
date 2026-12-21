import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 724289 through 725312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval724288 : Range fixed 724288 128 := verified_hot (by decide +kernel)
private theorem interval724416 : Range fixed 724416 128 := verified_hot (by decide +kernel)
private theorem interval724544 : Range fixed 724544 128 := verified_hot (by decide +kernel)
private theorem interval724672 : Range fixed 724672 128 := verified_hot (by decide +kernel)
private theorem interval724800 : Range fixed 724800 128 := verified_hot (by decide +kernel)
private theorem interval724928 : Range fixed 724928 128 := verified_hot (by decide +kernel)
private theorem interval725056 : Range fixed 725056 128 := verified_hot (by decide +kernel)
private theorem interval725184 : Range fixed 725184 128 := verified_hot (by decide +kernel)

theorem page705 : Range fixed 724288 1024 :=
  (((interval724288.append interval724416).append (interval724544.append interval724672)).append ((interval724800.append interval724928).append (interval725056.append interval725184)))

end Sic4.Anchor.Replay.GraphTrace
