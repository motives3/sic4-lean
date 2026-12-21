import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1059137 through 1060160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1059136 : Range fixed 1059136 128 := verified_hot (by decide +kernel)
private theorem interval1059264 : Range fixed 1059264 128 := verified_hot (by decide +kernel)
private theorem interval1059392 : Range fixed 1059392 128 := verified_hot (by decide +kernel)
private theorem interval1059520 : Range fixed 1059520 128 := verified_hot (by decide +kernel)
private theorem interval1059648 : Range fixed 1059648 128 := verified_hot (by decide +kernel)
private theorem interval1059776 : Range fixed 1059776 128 := verified_hot (by decide +kernel)
private theorem interval1059904 : Range fixed 1059904 128 := verified_hot (by decide +kernel)
private theorem interval1060032 : Range fixed 1060032 128 := verified_hot (by decide +kernel)

theorem page1032 : Range fixed 1059136 1024 :=
  (((interval1059136.append interval1059264).append (interval1059392.append interval1059520)).append ((interval1059648.append interval1059776).append (interval1059904.append interval1060032)))

end Sic4.Anchor.Replay.GraphTrace
