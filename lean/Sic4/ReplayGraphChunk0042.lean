import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 45377 through 46400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval45376 : Range fixed 45376 128 := verified_hot (by decide +kernel)
private theorem interval45504 : Range fixed 45504 128 := verified_hot (by decide +kernel)
private theorem interval45632 : Range fixed 45632 128 := verified_hot (by decide +kernel)
private theorem interval45760 : Range fixed 45760 128 := verified_hot (by decide +kernel)
private theorem interval45888 : Range fixed 45888 128 := verified_hot (by decide +kernel)
private theorem interval46016 : Range fixed 46016 128 := verified_hot (by decide +kernel)
private theorem interval46144 : Range fixed 46144 128 := verified_hot (by decide +kernel)
private theorem interval46272 : Range fixed 46272 128 := verified_hot (by decide +kernel)

theorem page42 : Range fixed 45376 1024 :=
  (((interval45376.append interval45504).append (interval45632.append interval45760)).append ((interval45888.append interval46016).append (interval46144.append interval46272)))

end Sic4.Anchor.Replay.GraphTrace
