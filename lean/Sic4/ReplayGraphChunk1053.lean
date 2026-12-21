import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1080641 through 1081664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1080640 : Range fixed 1080640 128 := verified_hot (by decide +kernel)
private theorem interval1080768 : Range fixed 1080768 128 := verified_hot (by decide +kernel)
private theorem interval1080896 : Range fixed 1080896 128 := verified_hot (by decide +kernel)
private theorem interval1081024 : Range fixed 1081024 128 := verified_hot (by decide +kernel)
private theorem interval1081152 : Range fixed 1081152 128 := verified_hot (by decide +kernel)
private theorem interval1081280 : Range fixed 1081280 128 := verified_hot (by decide +kernel)
private theorem interval1081408 : Range fixed 1081408 128 := verified_hot (by decide +kernel)
private theorem interval1081536 : Range fixed 1081536 128 := verified_hot (by decide +kernel)

theorem page1053 : Range fixed 1080640 1024 :=
  (((interval1080640.append interval1080768).append (interval1080896.append interval1081024)).append ((interval1081152.append interval1081280).append (interval1081408.append interval1081536)))

end Sic4.Anchor.Replay.GraphTrace
