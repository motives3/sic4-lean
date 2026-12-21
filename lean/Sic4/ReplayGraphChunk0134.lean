import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 139585 through 140608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval139584 : Range fixed 139584 128 := verified_hot (by decide +kernel)
private theorem interval139712 : Range fixed 139712 128 := verified_hot (by decide +kernel)
private theorem interval139840 : Range fixed 139840 128 := verified_hot (by decide +kernel)
private theorem interval139968 : Range fixed 139968 128 := verified_hot (by decide +kernel)
private theorem interval140096 : Range fixed 140096 128 := verified_hot (by decide +kernel)
private theorem interval140224 : Range fixed 140224 128 := verified_hot (by decide +kernel)
private theorem interval140352 : Range fixed 140352 128 := verified_hot (by decide +kernel)
private theorem interval140480 : Range fixed 140480 128 := verified_hot (by decide +kernel)

theorem page134 : Range fixed 139584 1024 :=
  (((interval139584.append interval139712).append (interval139840.append interval139968)).append ((interval140096.append interval140224).append (interval140352.append interval140480)))

end Sic4.Anchor.Replay.GraphTrace
