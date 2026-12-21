import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 873793 through 874816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval873792 : Range fixed 873792 128 := verified_hot (by decide +kernel)
private theorem interval873920 : Range fixed 873920 128 := verified_hot (by decide +kernel)
private theorem interval874048 : Range fixed 874048 128 := verified_hot (by decide +kernel)
private theorem interval874176 : Range fixed 874176 128 := verified_hot (by decide +kernel)
private theorem interval874304 : Range fixed 874304 128 := verified_hot (by decide +kernel)
private theorem interval874432 : Range fixed 874432 128 := verified_hot (by decide +kernel)
private theorem interval874560 : Range fixed 874560 128 := verified_hot (by decide +kernel)
private theorem interval874688 : Range fixed 874688 128 := verified_hot (by decide +kernel)

theorem page851 : Range fixed 873792 1024 :=
  (((interval873792.append interval873920).append (interval874048.append interval874176)).append ((interval874304.append interval874432).append (interval874560.append interval874688)))

end Sic4.Anchor.Replay.GraphTrace
