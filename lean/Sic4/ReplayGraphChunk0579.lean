import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 595265 through 596288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval595264 : Range fixed 595264 128 := verified_hot (by decide +kernel)
private theorem interval595392 : Range fixed 595392 128 := verified_hot (by decide +kernel)
private theorem interval595520 : Range fixed 595520 128 := verified_hot (by decide +kernel)
private theorem interval595648 : Range fixed 595648 128 := verified_hot (by decide +kernel)
private theorem interval595776 : Range fixed 595776 128 := verified_hot (by decide +kernel)
private theorem interval595904 : Range fixed 595904 128 := verified_hot (by decide +kernel)
private theorem interval596032 : Range fixed 596032 128 := verified_hot (by decide +kernel)
private theorem interval596160 : Range fixed 596160 128 := verified_hot (by decide +kernel)

theorem page579 : Range fixed 595264 1024 :=
  (((interval595264.append interval595392).append (interval595520.append interval595648)).append ((interval595776.append interval595904).append (interval596032.append interval596160)))

end Sic4.Anchor.Replay.GraphTrace
