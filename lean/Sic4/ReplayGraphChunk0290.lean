import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 299329 through 300352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval299328 : Range fixed 299328 128 := verified_hot (by decide +kernel)
private theorem interval299456 : Range fixed 299456 128 := verified_hot (by decide +kernel)
private theorem interval299584 : Range fixed 299584 128 := verified_hot (by decide +kernel)
private theorem interval299712 : Range fixed 299712 128 := verified_hot (by decide +kernel)
private theorem interval299840 : Range fixed 299840 128 := verified_hot (by decide +kernel)
private theorem interval299968 : Range fixed 299968 128 := verified_hot (by decide +kernel)
private theorem interval300096 : Range fixed 300096 128 := verified_hot (by decide +kernel)
private theorem interval300224 : Range fixed 300224 128 := verified_hot (by decide +kernel)

theorem page290 : Range fixed 299328 1024 :=
  (((interval299328.append interval299456).append (interval299584.append interval299712)).append ((interval299840.append interval299968).append (interval300096.append interval300224)))

end Sic4.Anchor.Replay.GraphTrace
