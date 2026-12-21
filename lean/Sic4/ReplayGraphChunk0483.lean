import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 496961 through 497984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval496960 : Range fixed 496960 128 := verified_hot (by decide +kernel)
private theorem interval497088 : Range fixed 497088 128 := verified_hot (by decide +kernel)
private theorem interval497216 : Range fixed 497216 128 := verified_hot (by decide +kernel)
private theorem interval497344 : Range fixed 497344 128 := verified_hot (by decide +kernel)
private theorem interval497472 : Range fixed 497472 128 := verified_hot (by decide +kernel)
private theorem interval497600 : Range fixed 497600 128 := verified_hot (by decide +kernel)
private theorem interval497728 : Range fixed 497728 128 := verified_hot (by decide +kernel)
private theorem interval497856 : Range fixed 497856 128 := verified_hot (by decide +kernel)

theorem page483 : Range fixed 496960 1024 :=
  (((interval496960.append interval497088).append (interval497216.append interval497344)).append ((interval497472.append interval497600).append (interval497728.append interval497856)))

end Sic4.Anchor.Replay.GraphTrace
