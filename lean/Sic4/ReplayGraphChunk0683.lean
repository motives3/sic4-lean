import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 701761 through 702784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval701760 : Range fixed 701760 128 := verified_hot (by decide +kernel)
private theorem interval701888 : Range fixed 701888 128 := verified_hot (by decide +kernel)
private theorem interval702016 : Range fixed 702016 128 := verified_hot (by decide +kernel)
private theorem interval702144 : Range fixed 702144 128 := verified_hot (by decide +kernel)
private theorem interval702272 : Range fixed 702272 128 := verified_hot (by decide +kernel)
private theorem interval702400 : Range fixed 702400 128 := verified_hot (by decide +kernel)
private theorem interval702528 : Range fixed 702528 128 := verified_hot (by decide +kernel)
private theorem interval702656 : Range fixed 702656 128 := verified_hot (by decide +kernel)

theorem page683 : Range fixed 701760 1024 :=
  (((interval701760.append interval701888).append (interval702016.append interval702144)).append ((interval702272.append interval702400).append (interval702528.append interval702656)))

end Sic4.Anchor.Replay.GraphTrace
