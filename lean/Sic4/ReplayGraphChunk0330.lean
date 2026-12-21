import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 340289 through 341312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval340288 : Range fixed 340288 128 := verified_hot (by decide +kernel)
private theorem interval340416 : Range fixed 340416 128 := verified_hot (by decide +kernel)
private theorem interval340544 : Range fixed 340544 128 := verified_hot (by decide +kernel)
private theorem interval340672 : Range fixed 340672 128 := verified_hot (by decide +kernel)
private theorem interval340800 : Range fixed 340800 128 := verified_hot (by decide +kernel)
private theorem interval340928 : Range fixed 340928 128 := verified_hot (by decide +kernel)
private theorem interval341056 : Range fixed 341056 128 := verified_hot (by decide +kernel)
private theorem interval341184 : Range fixed 341184 128 := verified_hot (by decide +kernel)

theorem page330 : Range fixed 340288 1024 :=
  (((interval340288.append interval340416).append (interval340544.append interval340672)).append ((interval340800.append interval340928).append (interval341056.append interval341184)))

end Sic4.Anchor.Replay.GraphTrace
