import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 450881 through 451904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval450880 : Range fixed 450880 128 := verified_hot (by decide +kernel)
private theorem interval451008 : Range fixed 451008 128 := verified_hot (by decide +kernel)
private theorem interval451136 : Range fixed 451136 128 := verified_hot (by decide +kernel)
private theorem interval451264 : Range fixed 451264 128 := verified_hot (by decide +kernel)
private theorem interval451392 : Range fixed 451392 128 := verified_hot (by decide +kernel)
private theorem interval451520 : Range fixed 451520 128 := verified_hot (by decide +kernel)
private theorem interval451648 : Range fixed 451648 128 := verified_hot (by decide +kernel)
private theorem interval451776 : Range fixed 451776 128 := verified_hot (by decide +kernel)

theorem page438 : Range fixed 450880 1024 :=
  (((interval450880.append interval451008).append (interval451136.append interval451264)).append ((interval451392.append interval451520).append (interval451648.append interval451776)))

end Sic4.Anchor.Replay.GraphTrace
