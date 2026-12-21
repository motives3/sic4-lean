import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 831809 through 832832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval831808 : Range fixed 831808 128 := verified_hot (by decide +kernel)
private theorem interval831936 : Range fixed 831936 128 := verified_hot (by decide +kernel)
private theorem interval832064 : Range fixed 832064 128 := verified_hot (by decide +kernel)
private theorem interval832192 : Range fixed 832192 128 := verified_hot (by decide +kernel)
private theorem interval832320 : Range fixed 832320 128 := verified_hot (by decide +kernel)
private theorem interval832448 : Range fixed 832448 128 := verified_hot (by decide +kernel)
private theorem interval832576 : Range fixed 832576 128 := verified_hot (by decide +kernel)
private theorem interval832704 : Range fixed 832704 128 := verified_hot (by decide +kernel)

theorem page810 : Range fixed 831808 1024 :=
  (((interval831808.append interval831936).append (interval832064.append interval832192)).append ((interval832320.append interval832448).append (interval832576.append interval832704)))

end Sic4.Anchor.Replay.GraphTrace
