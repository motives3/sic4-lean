import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 65857 through 66880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval65856 : Range fixed 65856 128 := verified_hot (by decide +kernel)
private theorem interval65984 : Range fixed 65984 128 := verified_hot (by decide +kernel)
private theorem interval66112 : Range fixed 66112 128 := verified_hot (by decide +kernel)
private theorem interval66240 : Range fixed 66240 128 := verified_hot (by decide +kernel)
private theorem interval66368 : Range fixed 66368 128 := verified_hot (by decide +kernel)
private theorem interval66496 : Range fixed 66496 128 := verified_hot (by decide +kernel)
private theorem interval66624 : Range fixed 66624 128 := verified_hot (by decide +kernel)
private theorem interval66752 : Range fixed 66752 128 := verified_hot (by decide +kernel)

theorem page62 : Range fixed 65856 1024 :=
  (((interval65856.append interval65984).append (interval66112.append interval66240)).append ((interval66368.append interval66496).append (interval66624.append interval66752)))

end Sic4.Anchor.Replay.GraphTrace
