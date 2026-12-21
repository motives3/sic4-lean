import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 755009 through 756032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval755008 : Range fixed 755008 128 := verified_hot (by decide +kernel)
private theorem interval755136 : Range fixed 755136 128 := verified_hot (by decide +kernel)
private theorem interval755264 : Range fixed 755264 128 := verified_hot (by decide +kernel)
private theorem interval755392 : Range fixed 755392 128 := verified_hot (by decide +kernel)
private theorem interval755520 : Range fixed 755520 128 := verified_hot (by decide +kernel)
private theorem interval755648 : Range fixed 755648 128 := verified_hot (by decide +kernel)
private theorem interval755776 : Range fixed 755776 128 := verified_hot (by decide +kernel)
private theorem interval755904 : Range fixed 755904 128 := verified_hot (by decide +kernel)

theorem page735 : Range fixed 755008 1024 :=
  (((interval755008.append interval755136).append (interval755264.append interval755392)).append ((interval755520.append interval755648).append (interval755776.append interval755904)))

end Sic4.Anchor.Replay.GraphTrace
