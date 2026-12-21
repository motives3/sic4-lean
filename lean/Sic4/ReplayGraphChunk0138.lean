import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 143681 through 144704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval143680 : Range fixed 143680 128 := verified_hot (by decide +kernel)
private theorem interval143808 : Range fixed 143808 128 := verified_hot (by decide +kernel)
private theorem interval143936 : Range fixed 143936 128 := verified_hot (by decide +kernel)
private theorem interval144064 : Range fixed 144064 128 := verified_hot (by decide +kernel)
private theorem interval144192 : Range fixed 144192 128 := verified_hot (by decide +kernel)
private theorem interval144320 : Range fixed 144320 128 := verified_hot (by decide +kernel)
private theorem interval144448 : Range fixed 144448 128 := verified_hot (by decide +kernel)
private theorem interval144576 : Range fixed 144576 128 := verified_hot (by decide +kernel)

theorem page138 : Range fixed 143680 1024 :=
  (((interval143680.append interval143808).append (interval143936.append interval144064)).append ((interval144192.append interval144320).append (interval144448.append interval144576)))

end Sic4.Anchor.Replay.GraphTrace
