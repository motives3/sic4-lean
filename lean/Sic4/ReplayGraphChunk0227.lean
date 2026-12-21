import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 234817 through 235840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval234816 : Range fixed 234816 128 := verified_hot (by decide +kernel)
private theorem interval234944 : Range fixed 234944 128 := verified_hot (by decide +kernel)
private theorem interval235072 : Range fixed 235072 128 := verified_hot (by decide +kernel)
private theorem interval235200 : Range fixed 235200 128 := verified_hot (by decide +kernel)
private theorem interval235328 : Range fixed 235328 128 := verified_hot (by decide +kernel)
private theorem interval235456 : Range fixed 235456 128 := verified_hot (by decide +kernel)
private theorem interval235584 : Range fixed 235584 128 := verified_hot (by decide +kernel)
private theorem interval235712 : Range fixed 235712 128 := verified_hot (by decide +kernel)

theorem page227 : Range fixed 234816 1024 :=
  (((interval234816.append interval234944).append (interval235072.append interval235200)).append ((interval235328.append interval235456).append (interval235584.append interval235712)))

end Sic4.Anchor.Replay.GraphTrace
