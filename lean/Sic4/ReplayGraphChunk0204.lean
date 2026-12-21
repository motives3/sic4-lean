import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 211265 through 212288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval211264 : Range fixed 211264 128 := verified_hot (by decide +kernel)
private theorem interval211392 : Range fixed 211392 128 := verified_hot (by decide +kernel)
private theorem interval211520 : Range fixed 211520 128 := verified_hot (by decide +kernel)
private theorem interval211648 : Range fixed 211648 128 := verified_hot (by decide +kernel)
private theorem interval211776 : Range fixed 211776 128 := verified_hot (by decide +kernel)
private theorem interval211904 : Range fixed 211904 128 := verified_hot (by decide +kernel)
private theorem interval212032 : Range fixed 212032 128 := verified_hot (by decide +kernel)
private theorem interval212160 : Range fixed 212160 128 := verified_hot (by decide +kernel)

theorem page204 : Range fixed 211264 1024 :=
  (((interval211264.append interval211392).append (interval211520.append interval211648)).append ((interval211776.append interval211904).append (interval212032.append interval212160)))

end Sic4.Anchor.Replay.GraphTrace
