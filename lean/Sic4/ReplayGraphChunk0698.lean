import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 717121 through 718144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval717120 : Range fixed 717120 128 := verified_hot (by decide +kernel)
private theorem interval717248 : Range fixed 717248 128 := verified_hot (by decide +kernel)
private theorem interval717376 : Range fixed 717376 128 := verified_hot (by decide +kernel)
private theorem interval717504 : Range fixed 717504 128 := verified_hot (by decide +kernel)
private theorem interval717632 : Range fixed 717632 128 := verified_hot (by decide +kernel)
private theorem interval717760 : Range fixed 717760 128 := verified_hot (by decide +kernel)
private theorem interval717888 : Range fixed 717888 128 := verified_hot (by decide +kernel)
private theorem interval718016 : Range fixed 718016 128 := verified_hot (by decide +kernel)

theorem page698 : Range fixed 717120 1024 :=
  (((interval717120.append interval717248).append (interval717376.append interval717504)).append ((interval717632.append interval717760).append (interval717888.append interval718016)))

end Sic4.Anchor.Replay.GraphTrace
