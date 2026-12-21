import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 992577 through 993600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval992576 : Range fixed 992576 128 := verified_hot (by decide +kernel)
private theorem interval992704 : Range fixed 992704 128 := verified_hot (by decide +kernel)
private theorem interval992832 : Range fixed 992832 128 := verified_hot (by decide +kernel)
private theorem interval992960 : Range fixed 992960 128 := verified_hot (by decide +kernel)
private theorem interval993088 : Range fixed 993088 128 := verified_hot (by decide +kernel)
private theorem interval993216 : Range fixed 993216 128 := verified_hot (by decide +kernel)
private theorem interval993344 : Range fixed 993344 128 := verified_hot (by decide +kernel)
private theorem interval993472 : Range fixed 993472 128 := verified_hot (by decide +kernel)

theorem page967 : Range fixed 992576 1024 :=
  (((interval992576.append interval992704).append (interval992832.append interval992960)).append ((interval993088.append interval993216).append (interval993344.append interval993472)))

end Sic4.Anchor.Replay.GraphTrace
