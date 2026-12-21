import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 36161 through 37184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval36160 : Range fixed 36160 128 := verified_hot (by decide +kernel)
private theorem interval36288 : Range fixed 36288 128 := verified_hot (by decide +kernel)
private theorem interval36416 : Range fixed 36416 128 := verified_hot (by decide +kernel)
private theorem interval36544 : Range fixed 36544 128 := verified_hot (by decide +kernel)
private theorem interval36672 : Range fixed 36672 128 := verified_hot (by decide +kernel)
private theorem interval36800 : Range fixed 36800 128 := verified_hot (by decide +kernel)
private theorem interval36928 : Range fixed 36928 128 := verified_hot (by decide +kernel)
private theorem interval37056 : Range fixed 37056 128 := verified_hot (by decide +kernel)

theorem page33 : Range fixed 36160 1024 :=
  (((interval36160.append interval36288).append (interval36416.append interval36544)).append ((interval36672.append interval36800).append (interval36928.append interval37056)))

end Sic4.Anchor.Replay.GraphTrace
