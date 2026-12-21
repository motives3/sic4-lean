import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 864577 through 865600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval864576 : Range fixed 864576 128 := verified_hot (by decide +kernel)
private theorem interval864704 : Range fixed 864704 128 := verified_hot (by decide +kernel)
private theorem interval864832 : Range fixed 864832 128 := verified_hot (by decide +kernel)
private theorem interval864960 : Range fixed 864960 128 := verified_hot (by decide +kernel)
private theorem interval865088 : Range fixed 865088 128 := verified_hot (by decide +kernel)
private theorem interval865216 : Range fixed 865216 128 := verified_hot (by decide +kernel)
private theorem interval865344 : Range fixed 865344 128 := verified_hot (by decide +kernel)
private theorem interval865472 : Range fixed 865472 128 := verified_hot (by decide +kernel)

theorem page842 : Range fixed 864576 1024 :=
  (((interval864576.append interval864704).append (interval864832.append interval864960)).append ((interval865088.append interval865216).append (interval865344.append interval865472)))

end Sic4.Anchor.Replay.GraphTrace
