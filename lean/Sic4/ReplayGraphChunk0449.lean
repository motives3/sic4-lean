import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 462145 through 463168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval462144 : Range fixed 462144 128 := verified_hot (by decide +kernel)
private theorem interval462272 : Range fixed 462272 128 := verified_hot (by decide +kernel)
private theorem interval462400 : Range fixed 462400 128 := verified_hot (by decide +kernel)
private theorem interval462528 : Range fixed 462528 128 := verified_hot (by decide +kernel)
private theorem interval462656 : Range fixed 462656 128 := verified_hot (by decide +kernel)
private theorem interval462784 : Range fixed 462784 128 := verified_hot (by decide +kernel)
private theorem interval462912 : Range fixed 462912 128 := verified_hot (by decide +kernel)
private theorem interval463040 : Range fixed 463040 128 := verified_hot (by decide +kernel)

theorem page449 : Range fixed 462144 1024 :=
  (((interval462144.append interval462272).append (interval462400.append interval462528)).append ((interval462656.append interval462784).append (interval462912.append interval463040)))

end Sic4.Anchor.Replay.GraphTrace
