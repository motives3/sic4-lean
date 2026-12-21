import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 939329 through 940352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval939328 : Range fixed 939328 128 := verified_hot (by decide +kernel)
private theorem interval939456 : Range fixed 939456 128 := verified_hot (by decide +kernel)
private theorem interval939584 : Range fixed 939584 128 := verified_hot (by decide +kernel)
private theorem interval939712 : Range fixed 939712 128 := verified_hot (by decide +kernel)
private theorem interval939840 : Range fixed 939840 128 := verified_hot (by decide +kernel)
private theorem interval939968 : Range fixed 939968 128 := verified_hot (by decide +kernel)
private theorem interval940096 : Range fixed 940096 128 := verified_hot (by decide +kernel)
private theorem interval940224 : Range fixed 940224 128 := verified_hot (by decide +kernel)

theorem page915 : Range fixed 939328 1024 :=
  (((interval939328.append interval939456).append (interval939584.append interval939712)).append ((interval939840.append interval939968).append (interval940096.append interval940224)))

end Sic4.Anchor.Replay.GraphTrace
