import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 961857 through 962880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval961856 : Range fixed 961856 128 := verified_hot (by decide +kernel)
private theorem interval961984 : Range fixed 961984 128 := verified_hot (by decide +kernel)
private theorem interval962112 : Range fixed 962112 128 := verified_hot (by decide +kernel)
private theorem interval962240 : Range fixed 962240 128 := verified_hot (by decide +kernel)
private theorem interval962368 : Range fixed 962368 128 := verified_hot (by decide +kernel)
private theorem interval962496 : Range fixed 962496 128 := verified_hot (by decide +kernel)
private theorem interval962624 : Range fixed 962624 128 := verified_hot (by decide +kernel)
private theorem interval962752 : Range fixed 962752 128 := verified_hot (by decide +kernel)

theorem page937 : Range fixed 961856 1024 :=
  (((interval961856.append interval961984).append (interval962112.append interval962240)).append ((interval962368.append interval962496).append (interval962624.append interval962752)))

end Sic4.Anchor.Replay.GraphTrace
