import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 30017 through 31040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval30016 : Range fixed 30016 128 := verified_hot (by decide +kernel)
private theorem interval30144 : Range fixed 30144 128 := verified_hot (by decide +kernel)
private theorem interval30272 : Range fixed 30272 128 := verified_hot (by decide +kernel)
private theorem interval30400 : Range fixed 30400 128 := verified_hot (by decide +kernel)
private theorem interval30528 : Range fixed 30528 128 := verified_hot (by decide +kernel)
private theorem interval30656 : Range fixed 30656 128 := verified_hot (by decide +kernel)
private theorem interval30784 : Range fixed 30784 128 := verified_hot (by decide +kernel)
private theorem interval30912 : Range fixed 30912 128 := verified_hot (by decide +kernel)

theorem page27 : Range fixed 30016 1024 :=
  (((interval30016.append interval30144).append (interval30272.append interval30400)).append ((interval30528.append interval30656).append (interval30784.append interval30912)))

end Sic4.Anchor.Replay.GraphTrace
