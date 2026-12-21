import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 358721 through 359744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval358720 : Range fixed 358720 128 := verified_hot (by decide +kernel)
private theorem interval358848 : Range fixed 358848 128 := verified_hot (by decide +kernel)
private theorem interval358976 : Range fixed 358976 128 := verified_hot (by decide +kernel)
private theorem interval359104 : Range fixed 359104 128 := verified_hot (by decide +kernel)
private theorem interval359232 : Range fixed 359232 128 := verified_hot (by decide +kernel)
private theorem interval359360 : Range fixed 359360 128 := verified_hot (by decide +kernel)
private theorem interval359488 : Range fixed 359488 128 := verified_hot (by decide +kernel)
private theorem interval359616 : Range fixed 359616 128 := verified_hot (by decide +kernel)

theorem page348 : Range fixed 358720 1024 :=
  (((interval358720.append interval358848).append (interval358976.append interval359104)).append ((interval359232.append interval359360).append (interval359488.append interval359616)))

end Sic4.Anchor.Replay.GraphTrace
