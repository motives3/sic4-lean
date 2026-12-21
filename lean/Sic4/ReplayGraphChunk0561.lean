import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 576833 through 577856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval576832 : Range fixed 576832 128 := verified_hot (by decide +kernel)
private theorem interval576960 : Range fixed 576960 128 := verified_hot (by decide +kernel)
private theorem interval577088 : Range fixed 577088 128 := verified_hot (by decide +kernel)
private theorem interval577216 : Range fixed 577216 128 := verified_hot (by decide +kernel)
private theorem interval577344 : Range fixed 577344 128 := verified_hot (by decide +kernel)
private theorem interval577472 : Range fixed 577472 128 := verified_hot (by decide +kernel)
private theorem interval577600 : Range fixed 577600 128 := verified_hot (by decide +kernel)
private theorem interval577728 : Range fixed 577728 128 := verified_hot (by decide +kernel)

theorem page561 : Range fixed 576832 1024 :=
  (((interval576832.append interval576960).append (interval577088.append interval577216)).append ((interval577344.append interval577472).append (interval577600.append interval577728)))

end Sic4.Anchor.Replay.GraphTrace
