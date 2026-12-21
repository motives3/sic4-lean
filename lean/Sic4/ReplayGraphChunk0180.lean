import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 186689 through 187712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval186688 : Range fixed 186688 128 := verified_hot (by decide +kernel)
private theorem interval186816 : Range fixed 186816 128 := verified_hot (by decide +kernel)
private theorem interval186944 : Range fixed 186944 128 := verified_hot (by decide +kernel)
private theorem interval187072 : Range fixed 187072 128 := verified_hot (by decide +kernel)
private theorem interval187200 : Range fixed 187200 128 := verified_hot (by decide +kernel)
private theorem interval187328 : Range fixed 187328 128 := verified_hot (by decide +kernel)
private theorem interval187456 : Range fixed 187456 128 := verified_hot (by decide +kernel)
private theorem interval187584 : Range fixed 187584 128 := verified_hot (by decide +kernel)

theorem page180 : Range fixed 186688 1024 :=
  (((interval186688.append interval186816).append (interval186944.append interval187072)).append ((interval187200.append interval187328).append (interval187456.append interval187584)))

end Sic4.Anchor.Replay.GraphTrace
