import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1057089 through 1058112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1057088 : Range fixed 1057088 128 := verified_hot (by decide +kernel)
private theorem interval1057216 : Range fixed 1057216 128 := verified_hot (by decide +kernel)
private theorem interval1057344 : Range fixed 1057344 128 := verified_hot (by decide +kernel)
private theorem interval1057472 : Range fixed 1057472 128 := verified_hot (by decide +kernel)
private theorem interval1057600 : Range fixed 1057600 128 := verified_hot (by decide +kernel)
private theorem interval1057728 : Range fixed 1057728 128 := verified_hot (by decide +kernel)
private theorem interval1057856 : Range fixed 1057856 128 := verified_hot (by decide +kernel)
private theorem interval1057984 : Range fixed 1057984 128 := verified_hot (by decide +kernel)

theorem page1030 : Range fixed 1057088 1024 :=
  (((interval1057088.append interval1057216).append (interval1057344.append interval1057472)).append ((interval1057600.append interval1057728).append (interval1057856.append interval1057984)))

end Sic4.Anchor.Replay.GraphTrace
