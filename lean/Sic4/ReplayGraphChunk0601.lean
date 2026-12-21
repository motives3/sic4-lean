import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 617793 through 618816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval617792 : Range fixed 617792 128 := verified_hot (by decide +kernel)
private theorem interval617920 : Range fixed 617920 128 := verified_hot (by decide +kernel)
private theorem interval618048 : Range fixed 618048 128 := verified_hot (by decide +kernel)
private theorem interval618176 : Range fixed 618176 128 := verified_hot (by decide +kernel)
private theorem interval618304 : Range fixed 618304 128 := verified_hot (by decide +kernel)
private theorem interval618432 : Range fixed 618432 128 := verified_hot (by decide +kernel)
private theorem interval618560 : Range fixed 618560 128 := verified_hot (by decide +kernel)
private theorem interval618688 : Range fixed 618688 128 := verified_hot (by decide +kernel)

theorem page601 : Range fixed 617792 1024 :=
  (((interval617792.append interval617920).append (interval618048.append interval618176)).append ((interval618304.append interval618432).append (interval618560.append interval618688)))

end Sic4.Anchor.Replay.GraphTrace
