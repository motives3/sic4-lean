import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1056065 through 1057088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1056064 : Range fixed 1056064 128 := verified_hot (by decide +kernel)
private theorem interval1056192 : Range fixed 1056192 128 := verified_hot (by decide +kernel)
private theorem interval1056320 : Range fixed 1056320 128 := verified_hot (by decide +kernel)
private theorem interval1056448 : Range fixed 1056448 128 := verified_hot (by decide +kernel)
private theorem interval1056576 : Range fixed 1056576 128 := verified_hot (by decide +kernel)
private theorem interval1056704 : Range fixed 1056704 128 := verified_hot (by decide +kernel)
private theorem interval1056832 : Range fixed 1056832 128 := verified_hot (by decide +kernel)
private theorem interval1056960 : Range fixed 1056960 128 := verified_hot (by decide +kernel)

theorem page1029 : Range fixed 1056064 1024 :=
  (((interval1056064.append interval1056192).append (interval1056320.append interval1056448)).append ((interval1056576.append interval1056704).append (interval1056832.append interval1056960)))

end Sic4.Anchor.Replay.GraphTrace
