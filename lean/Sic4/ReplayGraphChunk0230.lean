import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 237889 through 238912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval237888 : Range fixed 237888 128 := verified_hot (by decide +kernel)
private theorem interval238016 : Range fixed 238016 128 := verified_hot (by decide +kernel)
private theorem interval238144 : Range fixed 238144 128 := verified_hot (by decide +kernel)
private theorem interval238272 : Range fixed 238272 128 := verified_hot (by decide +kernel)
private theorem interval238400 : Range fixed 238400 128 := verified_hot (by decide +kernel)
private theorem interval238528 : Range fixed 238528 128 := verified_hot (by decide +kernel)
private theorem interval238656 : Range fixed 238656 128 := verified_hot (by decide +kernel)
private theorem interval238784 : Range fixed 238784 128 := verified_hot (by decide +kernel)

theorem page230 : Range fixed 237888 1024 :=
  (((interval237888.append interval238016).append (interval238144.append interval238272)).append ((interval238400.append interval238528).append (interval238656.append interval238784)))

end Sic4.Anchor.Replay.GraphTrace
