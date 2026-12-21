import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 695617 through 696640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval695616 : Range fixed 695616 128 := verified_hot (by decide +kernel)
private theorem interval695744 : Range fixed 695744 128 := verified_hot (by decide +kernel)
private theorem interval695872 : Range fixed 695872 128 := verified_hot (by decide +kernel)
private theorem interval696000 : Range fixed 696000 128 := verified_hot (by decide +kernel)
private theorem interval696128 : Range fixed 696128 128 := verified_hot (by decide +kernel)
private theorem interval696256 : Range fixed 696256 128 := verified_hot (by decide +kernel)
private theorem interval696384 : Range fixed 696384 128 := verified_hot (by decide +kernel)
private theorem interval696512 : Range fixed 696512 128 := verified_hot (by decide +kernel)

theorem page677 : Range fixed 695616 1024 :=
  (((interval695616.append interval695744).append (interval695872.append interval696000)).append ((interval696128.append interval696256).append (interval696384.append interval696512)))

end Sic4.Anchor.Replay.GraphTrace
