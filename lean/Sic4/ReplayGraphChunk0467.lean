import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 480577 through 481600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval480576 : Range fixed 480576 128 := verified_hot (by decide +kernel)
private theorem interval480704 : Range fixed 480704 128 := verified_hot (by decide +kernel)
private theorem interval480832 : Range fixed 480832 128 := verified_hot (by decide +kernel)
private theorem interval480960 : Range fixed 480960 128 := verified_hot (by decide +kernel)
private theorem interval481088 : Range fixed 481088 128 := verified_hot (by decide +kernel)
private theorem interval481216 : Range fixed 481216 128 := verified_hot (by decide +kernel)
private theorem interval481344 : Range fixed 481344 128 := verified_hot (by decide +kernel)
private theorem interval481472 : Range fixed 481472 128 := verified_hot (by decide +kernel)

theorem page467 : Range fixed 480576 1024 :=
  (((interval480576.append interval480704).append (interval480832.append interval480960)).append ((interval481088.append interval481216).append (interval481344.append interval481472)))

end Sic4.Anchor.Replay.GraphTrace
