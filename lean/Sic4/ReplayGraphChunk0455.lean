import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 468289 through 469312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval468288 : Range fixed 468288 128 := verified_hot (by decide +kernel)
private theorem interval468416 : Range fixed 468416 128 := verified_hot (by decide +kernel)
private theorem interval468544 : Range fixed 468544 128 := verified_hot (by decide +kernel)
private theorem interval468672 : Range fixed 468672 128 := verified_hot (by decide +kernel)
private theorem interval468800 : Range fixed 468800 128 := verified_hot (by decide +kernel)
private theorem interval468928 : Range fixed 468928 128 := verified_hot (by decide +kernel)
private theorem interval469056 : Range fixed 469056 128 := verified_hot (by decide +kernel)
private theorem interval469184 : Range fixed 469184 128 := verified_hot (by decide +kernel)

theorem page455 : Range fixed 468288 1024 :=
  (((interval468288.append interval468416).append (interval468544.append interval468672)).append ((interval468800.append interval468928).append (interval469056.append interval469184)))

end Sic4.Anchor.Replay.GraphTrace
