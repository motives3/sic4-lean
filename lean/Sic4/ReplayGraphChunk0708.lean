import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 727361 through 728384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval727360 : Range fixed 727360 128 := verified_hot (by decide +kernel)
private theorem interval727488 : Range fixed 727488 128 := verified_hot (by decide +kernel)
private theorem interval727616 : Range fixed 727616 128 := verified_hot (by decide +kernel)
private theorem interval727744 : Range fixed 727744 128 := verified_hot (by decide +kernel)
private theorem interval727872 : Range fixed 727872 128 := verified_hot (by decide +kernel)
private theorem interval728000 : Range fixed 728000 128 := verified_hot (by decide +kernel)
private theorem interval728128 : Range fixed 728128 128 := verified_hot (by decide +kernel)
private theorem interval728256 : Range fixed 728256 128 := verified_hot (by decide +kernel)

theorem page708 : Range fixed 727360 1024 :=
  (((interval727360.append interval727488).append (interval727616.append interval727744)).append ((interval727872.append interval728000).append (interval728128.append interval728256)))

end Sic4.Anchor.Replay.GraphTrace
