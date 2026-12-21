import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 84289 through 85312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval84288 : Range fixed 84288 128 := verified_hot (by decide +kernel)
private theorem interval84416 : Range fixed 84416 128 := verified_hot (by decide +kernel)
private theorem interval84544 : Range fixed 84544 128 := verified_hot (by decide +kernel)
private theorem interval84672 : Range fixed 84672 128 := verified_hot (by decide +kernel)
private theorem interval84800 : Range fixed 84800 128 := verified_hot (by decide +kernel)
private theorem interval84928 : Range fixed 84928 128 := verified_hot (by decide +kernel)
private theorem interval85056 : Range fixed 85056 128 := verified_hot (by decide +kernel)
private theorem interval85184 : Range fixed 85184 128 := verified_hot (by decide +kernel)

theorem page80 : Range fixed 84288 1024 :=
  (((interval84288.append interval84416).append (interval84544.append interval84672)).append ((interval84800.append interval84928).append (interval85056.append interval85184)))

end Sic4.Anchor.Replay.GraphTrace
