import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 221505 through 222528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval221504 : Range fixed 221504 128 := verified_hot (by decide +kernel)
private theorem interval221632 : Range fixed 221632 128 := verified_hot (by decide +kernel)
private theorem interval221760 : Range fixed 221760 128 := verified_hot (by decide +kernel)
private theorem interval221888 : Range fixed 221888 128 := verified_hot (by decide +kernel)
private theorem interval222016 : Range fixed 222016 128 := verified_hot (by decide +kernel)
private theorem interval222144 : Range fixed 222144 128 := verified_hot (by decide +kernel)
private theorem interval222272 : Range fixed 222272 128 := verified_hot (by decide +kernel)
private theorem interval222400 : Range fixed 222400 128 := verified_hot (by decide +kernel)

theorem page214 : Range fixed 221504 1024 :=
  (((interval221504.append interval221632).append (interval221760.append interval221888)).append ((interval222016.append interval222144).append (interval222272.append interval222400)))

end Sic4.Anchor.Replay.GraphTrace
