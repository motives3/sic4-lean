import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 96577 through 97600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval96576 : Range fixed 96576 128 := verified_hot (by decide +kernel)
private theorem interval96704 : Range fixed 96704 128 := verified_hot (by decide +kernel)
private theorem interval96832 : Range fixed 96832 128 := verified_hot (by decide +kernel)
private theorem interval96960 : Range fixed 96960 128 := verified_hot (by decide +kernel)
private theorem interval97088 : Range fixed 97088 128 := verified_hot (by decide +kernel)
private theorem interval97216 : Range fixed 97216 128 := verified_hot (by decide +kernel)
private theorem interval97344 : Range fixed 97344 128 := verified_hot (by decide +kernel)
private theorem interval97472 : Range fixed 97472 128 := verified_hot (by decide +kernel)

theorem page92 : Range fixed 96576 1024 :=
  (((interval96576.append interval96704).append (interval96832.append interval96960)).append ((interval97088.append interval97216).append (interval97344.append interval97472)))

end Sic4.Anchor.Replay.GraphTrace
