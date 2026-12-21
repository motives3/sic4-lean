import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1022273 through 1023296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1022272 : Range fixed 1022272 128 := verified_hot (by decide +kernel)
private theorem interval1022400 : Range fixed 1022400 128 := verified_hot (by decide +kernel)
private theorem interval1022528 : Range fixed 1022528 128 := verified_hot (by decide +kernel)
private theorem interval1022656 : Range fixed 1022656 128 := verified_hot (by decide +kernel)
private theorem interval1022784 : Range fixed 1022784 128 := verified_hot (by decide +kernel)
private theorem interval1022912 : Range fixed 1022912 128 := verified_hot (by decide +kernel)
private theorem interval1023040 : Range fixed 1023040 128 := verified_hot (by decide +kernel)
private theorem interval1023168 : Range fixed 1023168 128 := verified_hot (by decide +kernel)

theorem page996 : Range fixed 1022272 1024 :=
  (((interval1022272.append interval1022400).append (interval1022528.append interval1022656)).append ((interval1022784.append interval1022912).append (interval1023040.append interval1023168)))

end Sic4.Anchor.Replay.GraphTrace
