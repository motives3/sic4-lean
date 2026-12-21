import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 210241 through 211264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval210240 : Range fixed 210240 128 := verified_hot (by decide +kernel)
private theorem interval210368 : Range fixed 210368 128 := verified_hot (by decide +kernel)
private theorem interval210496 : Range fixed 210496 128 := verified_hot (by decide +kernel)
private theorem interval210624 : Range fixed 210624 128 := verified_hot (by decide +kernel)
private theorem interval210752 : Range fixed 210752 128 := verified_hot (by decide +kernel)
private theorem interval210880 : Range fixed 210880 128 := verified_hot (by decide +kernel)
private theorem interval211008 : Range fixed 211008 128 := verified_hot (by decide +kernel)
private theorem interval211136 : Range fixed 211136 128 := verified_hot (by decide +kernel)

theorem page203 : Range fixed 210240 1024 :=
  (((interval210240.append interval210368).append (interval210496.append interval210624)).append ((interval210752.append interval210880).append (interval211008.append interval211136)))

end Sic4.Anchor.Replay.GraphTrace
