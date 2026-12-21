import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 193857 through 194880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval193856 : Range fixed 193856 128 := verified_hot (by decide +kernel)
private theorem interval193984 : Range fixed 193984 128 := verified_hot (by decide +kernel)
private theorem interval194112 : Range fixed 194112 128 := verified_hot (by decide +kernel)
private theorem interval194240 : Range fixed 194240 128 := verified_hot (by decide +kernel)
private theorem interval194368 : Range fixed 194368 128 := verified_hot (by decide +kernel)
private theorem interval194496 : Range fixed 194496 128 := verified_hot (by decide +kernel)
private theorem interval194624 : Range fixed 194624 128 := verified_hot (by decide +kernel)
private theorem interval194752 : Range fixed 194752 128 := verified_hot (by decide +kernel)

theorem page187 : Range fixed 193856 1024 :=
  (((interval193856.append interval193984).append (interval194112.append interval194240)).append ((interval194368.append interval194496).append (interval194624.append interval194752)))

end Sic4.Anchor.Replay.GraphTrace
