import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 116033 through 117056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval116032 : Range fixed 116032 128 := verified_hot (by decide +kernel)
private theorem interval116160 : Range fixed 116160 128 := verified_hot (by decide +kernel)
private theorem interval116288 : Range fixed 116288 128 := verified_hot (by decide +kernel)
private theorem interval116416 : Range fixed 116416 128 := verified_hot (by decide +kernel)
private theorem interval116544 : Range fixed 116544 128 := verified_hot (by decide +kernel)
private theorem interval116672 : Range fixed 116672 128 := verified_hot (by decide +kernel)
private theorem interval116800 : Range fixed 116800 128 := verified_hot (by decide +kernel)
private theorem interval116928 : Range fixed 116928 128 := verified_hot (by decide +kernel)

theorem page111 : Range fixed 116032 1024 :=
  (((interval116032.append interval116160).append (interval116288.append interval116416)).append ((interval116544.append interval116672).append (interval116800.append interval116928)))

end Sic4.Anchor.Replay.GraphTrace
