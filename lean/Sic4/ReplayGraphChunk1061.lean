import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1088833 through 1089856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1088832 : Range fixed 1088832 128 := verified_hot (by decide +kernel)
private theorem interval1088960 : Range fixed 1088960 128 := verified_hot (by decide +kernel)
private theorem interval1089088 : Range fixed 1089088 128 := verified_hot (by decide +kernel)
private theorem interval1089216 : Range fixed 1089216 128 := verified_hot (by decide +kernel)
private theorem interval1089344 : Range fixed 1089344 128 := verified_hot (by decide +kernel)
private theorem interval1089472 : Range fixed 1089472 128 := verified_hot (by decide +kernel)
private theorem interval1089600 : Range fixed 1089600 128 := verified_hot (by decide +kernel)
private theorem interval1089728 : Range fixed 1089728 128 := verified_hot (by decide +kernel)

theorem page1061 : Range fixed 1088832 1024 :=
  (((interval1088832.append interval1088960).append (interval1089088.append interval1089216)).append ((interval1089344.append interval1089472).append (interval1089600.append interval1089728)))

end Sic4.Anchor.Replay.GraphTrace
