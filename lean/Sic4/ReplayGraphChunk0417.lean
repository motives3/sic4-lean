import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 429377 through 430400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval429376 : Range fixed 429376 128 := verified_hot (by decide +kernel)
private theorem interval429504 : Range fixed 429504 128 := verified_hot (by decide +kernel)
private theorem interval429632 : Range fixed 429632 128 := verified_hot (by decide +kernel)
private theorem interval429760 : Range fixed 429760 128 := verified_hot (by decide +kernel)
private theorem interval429888 : Range fixed 429888 128 := verified_hot (by decide +kernel)
private theorem interval430016 : Range fixed 430016 128 := verified_hot (by decide +kernel)
private theorem interval430144 : Range fixed 430144 128 := verified_hot (by decide +kernel)
private theorem interval430272 : Range fixed 430272 128 := verified_hot (by decide +kernel)

theorem page417 : Range fixed 429376 1024 :=
  (((interval429376.append interval429504).append (interval429632.append interval429760)).append ((interval429888.append interval430016).append (interval430144.append interval430272)))

end Sic4.Anchor.Replay.GraphTrace
