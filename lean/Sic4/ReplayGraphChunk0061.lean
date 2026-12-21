import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 64833 through 65856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval64832 : Range fixed 64832 128 := verified_hot (by decide +kernel)
private theorem interval64960 : Range fixed 64960 128 := verified_hot (by decide +kernel)
private theorem interval65088 : Range fixed 65088 128 := verified_hot (by decide +kernel)
private theorem interval65216 : Range fixed 65216 128 := verified_hot (by decide +kernel)
private theorem interval65344 : Range fixed 65344 128 := verified_hot (by decide +kernel)
private theorem interval65472 : Range fixed 65472 128 := verified_hot (by decide +kernel)
private theorem interval65600 : Range fixed 65600 128 := verified_hot (by decide +kernel)
private theorem interval65728 : Range fixed 65728 128 := verified_hot (by decide +kernel)

theorem page61 : Range fixed 64832 1024 :=
  (((interval64832.append interval64960).append (interval65088.append interval65216)).append ((interval65344.append interval65472).append (interval65600.append interval65728)))

end Sic4.Anchor.Replay.GraphTrace
