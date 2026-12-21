import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 97601 through 98624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval97600 : Range fixed 97600 128 := verified_hot (by decide +kernel)
private theorem interval97728 : Range fixed 97728 128 := verified_hot (by decide +kernel)
private theorem interval97856 : Range fixed 97856 128 := verified_hot (by decide +kernel)
private theorem interval97984 : Range fixed 97984 128 := verified_hot (by decide +kernel)
private theorem interval98112 : Range fixed 98112 128 := verified_hot (by decide +kernel)
private theorem interval98240 : Range fixed 98240 128 := verified_hot (by decide +kernel)
private theorem interval98368 : Range fixed 98368 128 := verified_hot (by decide +kernel)
private theorem interval98496 : Range fixed 98496 128 := verified_hot (by decide +kernel)

theorem page93 : Range fixed 97600 1024 :=
  (((interval97600.append interval97728).append (interval97856.append interval97984)).append ((interval98112.append interval98240).append (interval98368.append interval98496)))

end Sic4.Anchor.Replay.GraphTrace
