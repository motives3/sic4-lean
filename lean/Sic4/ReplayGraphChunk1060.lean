import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1087809 through 1088832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1087808 : Range fixed 1087808 128 := verified_hot (by decide +kernel)
private theorem interval1087936 : Range fixed 1087936 128 := verified_hot (by decide +kernel)
private theorem interval1088064 : Range fixed 1088064 128 := verified_hot (by decide +kernel)
private theorem interval1088192 : Range fixed 1088192 128 := verified_hot (by decide +kernel)
private theorem interval1088320 : Range fixed 1088320 128 := verified_hot (by decide +kernel)
private theorem interval1088448 : Range fixed 1088448 128 := verified_hot (by decide +kernel)
private theorem interval1088576 : Range fixed 1088576 128 := verified_hot (by decide +kernel)
private theorem interval1088704 : Range fixed 1088704 128 := verified_hot (by decide +kernel)

theorem page1060 : Range fixed 1087808 1024 :=
  (((interval1087808.append interval1087936).append (interval1088064.append interval1088192)).append ((interval1088320.append interval1088448).append (interval1088576.append interval1088704)))

end Sic4.Anchor.Replay.GraphTrace
