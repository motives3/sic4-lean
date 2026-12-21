import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 495937 through 496960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval495936 : Range fixed 495936 128 := verified_hot (by decide +kernel)
private theorem interval496064 : Range fixed 496064 128 := verified_hot (by decide +kernel)
private theorem interval496192 : Range fixed 496192 128 := verified_hot (by decide +kernel)
private theorem interval496320 : Range fixed 496320 128 := verified_hot (by decide +kernel)
private theorem interval496448 : Range fixed 496448 128 := verified_hot (by decide +kernel)
private theorem interval496576 : Range fixed 496576 128 := verified_hot (by decide +kernel)
private theorem interval496704 : Range fixed 496704 128 := verified_hot (by decide +kernel)
private theorem interval496832 : Range fixed 496832 128 := verified_hot (by decide +kernel)

theorem page482 : Range fixed 495936 1024 :=
  (((interval495936.append interval496064).append (interval496192.append interval496320)).append ((interval496448.append interval496576).append (interval496704.append interval496832)))

end Sic4.Anchor.Replay.GraphTrace
