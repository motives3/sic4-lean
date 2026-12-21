import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 707905 through 708928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval707904 : Range fixed 707904 128 := verified_hot (by decide +kernel)
private theorem interval708032 : Range fixed 708032 128 := verified_hot (by decide +kernel)
private theorem interval708160 : Range fixed 708160 128 := verified_hot (by decide +kernel)
private theorem interval708288 : Range fixed 708288 128 := verified_hot (by decide +kernel)
private theorem interval708416 : Range fixed 708416 128 := verified_hot (by decide +kernel)
private theorem interval708544 : Range fixed 708544 128 := verified_hot (by decide +kernel)
private theorem interval708672 : Range fixed 708672 128 := verified_hot (by decide +kernel)
private theorem interval708800 : Range fixed 708800 128 := verified_hot (by decide +kernel)

theorem page689 : Range fixed 707904 1024 :=
  (((interval707904.append interval708032).append (interval708160.append interval708288)).append ((interval708416.append interval708544).append (interval708672.append interval708800)))

end Sic4.Anchor.Replay.GraphTrace
