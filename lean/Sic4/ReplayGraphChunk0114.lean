import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 119105 through 120128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval119104 : Range fixed 119104 128 := verified_hot (by decide +kernel)
private theorem interval119232 : Range fixed 119232 128 := verified_hot (by decide +kernel)
private theorem interval119360 : Range fixed 119360 128 := verified_hot (by decide +kernel)
private theorem interval119488 : Range fixed 119488 128 := verified_hot (by decide +kernel)
private theorem interval119616 : Range fixed 119616 128 := verified_hot (by decide +kernel)
private theorem interval119744 : Range fixed 119744 128 := verified_hot (by decide +kernel)
private theorem interval119872 : Range fixed 119872 128 := verified_hot (by decide +kernel)
private theorem interval120000 : Range fixed 120000 128 := verified_hot (by decide +kernel)

theorem page114 : Range fixed 119104 1024 :=
  (((interval119104.append interval119232).append (interval119360.append interval119488)).append ((interval119616.append interval119744).append (interval119872.append interval120000)))

end Sic4.Anchor.Replay.GraphTrace
