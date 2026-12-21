import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 974145 through 975168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval974144 : Range fixed 974144 128 := verified_hot (by decide +kernel)
private theorem interval974272 : Range fixed 974272 128 := verified_hot (by decide +kernel)
private theorem interval974400 : Range fixed 974400 128 := verified_hot (by decide +kernel)
private theorem interval974528 : Range fixed 974528 128 := verified_hot (by decide +kernel)
private theorem interval974656 : Range fixed 974656 128 := verified_hot (by decide +kernel)
private theorem interval974784 : Range fixed 974784 128 := verified_hot (by decide +kernel)
private theorem interval974912 : Range fixed 974912 128 := verified_hot (by decide +kernel)
private theorem interval975040 : Range fixed 975040 128 := verified_hot (by decide +kernel)

theorem page949 : Range fixed 974144 1024 :=
  (((interval974144.append interval974272).append (interval974400.append interval974528)).append ((interval974656.append interval974784).append (interval974912.append interval975040)))

end Sic4.Anchor.Replay.GraphTrace
