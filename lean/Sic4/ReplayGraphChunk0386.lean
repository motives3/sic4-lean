import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 397633 through 398656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval397632 : Range fixed 397632 128 := verified_hot (by decide +kernel)
private theorem interval397760 : Range fixed 397760 128 := verified_hot (by decide +kernel)
private theorem interval397888 : Range fixed 397888 128 := verified_hot (by decide +kernel)
private theorem interval398016 : Range fixed 398016 128 := verified_hot (by decide +kernel)
private theorem interval398144 : Range fixed 398144 128 := verified_hot (by decide +kernel)
private theorem interval398272 : Range fixed 398272 128 := verified_hot (by decide +kernel)
private theorem interval398400 : Range fixed 398400 128 := verified_hot (by decide +kernel)
private theorem interval398528 : Range fixed 398528 128 := verified_hot (by decide +kernel)

theorem page386 : Range fixed 397632 1024 :=
  (((interval397632.append interval397760).append (interval397888.append interval398016)).append ((interval398144.append interval398272).append (interval398400.append interval398528)))

end Sic4.Anchor.Replay.GraphTrace
