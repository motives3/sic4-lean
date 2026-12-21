import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 775489 through 776512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval775488 : Range fixed 775488 128 := verified_hot (by decide +kernel)
private theorem interval775616 : Range fixed 775616 128 := verified_hot (by decide +kernel)
private theorem interval775744 : Range fixed 775744 128 := verified_hot (by decide +kernel)
private theorem interval775872 : Range fixed 775872 128 := verified_hot (by decide +kernel)
private theorem interval776000 : Range fixed 776000 128 := verified_hot (by decide +kernel)
private theorem interval776128 : Range fixed 776128 128 := verified_hot (by decide +kernel)
private theorem interval776256 : Range fixed 776256 128 := verified_hot (by decide +kernel)
private theorem interval776384 : Range fixed 776384 128 := verified_hot (by decide +kernel)

theorem page755 : Range fixed 775488 1024 :=
  (((interval775488.append interval775616).append (interval775744.append interval775872)).append ((interval776000.append interval776128).append (interval776256.append interval776384)))

end Sic4.Anchor.Replay.GraphTrace
