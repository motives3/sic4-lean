import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 710977 through 712000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval710976 : Range fixed 710976 128 := verified_hot (by decide +kernel)
private theorem interval711104 : Range fixed 711104 128 := verified_hot (by decide +kernel)
private theorem interval711232 : Range fixed 711232 128 := verified_hot (by decide +kernel)
private theorem interval711360 : Range fixed 711360 128 := verified_hot (by decide +kernel)
private theorem interval711488 : Range fixed 711488 128 := verified_hot (by decide +kernel)
private theorem interval711616 : Range fixed 711616 128 := verified_hot (by decide +kernel)
private theorem interval711744 : Range fixed 711744 128 := verified_hot (by decide +kernel)
private theorem interval711872 : Range fixed 711872 128 := verified_hot (by decide +kernel)

theorem page692 : Range fixed 710976 1024 :=
  (((interval710976.append interval711104).append (interval711232.append interval711360)).append ((interval711488.append interval711616).append (interval711744.append interval711872)))

end Sic4.Anchor.Replay.GraphTrace
