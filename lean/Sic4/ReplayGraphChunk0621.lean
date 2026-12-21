import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 638273 through 639296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval638272 : Range fixed 638272 128 := verified_hot (by decide +kernel)
private theorem interval638400 : Range fixed 638400 128 := verified_hot (by decide +kernel)
private theorem interval638528 : Range fixed 638528 128 := verified_hot (by decide +kernel)
private theorem interval638656 : Range fixed 638656 128 := verified_hot (by decide +kernel)
private theorem interval638784 : Range fixed 638784 128 := verified_hot (by decide +kernel)
private theorem interval638912 : Range fixed 638912 128 := verified_hot (by decide +kernel)
private theorem interval639040 : Range fixed 639040 128 := verified_hot (by decide +kernel)
private theorem interval639168 : Range fixed 639168 128 := verified_hot (by decide +kernel)

theorem page621 : Range fixed 638272 1024 :=
  (((interval638272.append interval638400).append (interval638528.append interval638656)).append ((interval638784.append interval638912).append (interval639040.append interval639168)))

end Sic4.Anchor.Replay.GraphTrace
