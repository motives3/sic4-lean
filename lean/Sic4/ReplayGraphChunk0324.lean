import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 334145 through 335168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval334144 : Range fixed 334144 128 := verified_hot (by decide +kernel)
private theorem interval334272 : Range fixed 334272 128 := verified_hot (by decide +kernel)
private theorem interval334400 : Range fixed 334400 128 := verified_hot (by decide +kernel)
private theorem interval334528 : Range fixed 334528 128 := verified_hot (by decide +kernel)
private theorem interval334656 : Range fixed 334656 128 := verified_hot (by decide +kernel)
private theorem interval334784 : Range fixed 334784 128 := verified_hot (by decide +kernel)
private theorem interval334912 : Range fixed 334912 128 := verified_hot (by decide +kernel)
private theorem interval335040 : Range fixed 335040 128 := verified_hot (by decide +kernel)

theorem page324 : Range fixed 334144 1024 :=
  (((interval334144.append interval334272).append (interval334400.append interval334528)).append ((interval334656.append interval334784).append (interval334912.append interval335040)))

end Sic4.Anchor.Replay.GraphTrace
