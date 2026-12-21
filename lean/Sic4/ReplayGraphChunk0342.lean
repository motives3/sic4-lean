import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 352577 through 353600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval352576 : Range fixed 352576 128 := verified_hot (by decide +kernel)
private theorem interval352704 : Range fixed 352704 128 := verified_hot (by decide +kernel)
private theorem interval352832 : Range fixed 352832 128 := verified_hot (by decide +kernel)
private theorem interval352960 : Range fixed 352960 128 := verified_hot (by decide +kernel)
private theorem interval353088 : Range fixed 353088 128 := verified_hot (by decide +kernel)
private theorem interval353216 : Range fixed 353216 128 := verified_hot (by decide +kernel)
private theorem interval353344 : Range fixed 353344 128 := verified_hot (by decide +kernel)
private theorem interval353472 : Range fixed 353472 128 := verified_hot (by decide +kernel)

theorem page342 : Range fixed 352576 1024 :=
  (((interval352576.append interval352704).append (interval352832.append interval352960)).append ((interval353088.append interval353216).append (interval353344.append interval353472)))

end Sic4.Anchor.Replay.GraphTrace
