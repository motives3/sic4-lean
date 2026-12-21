import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 70977 through 72000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval70976 : Range fixed 70976 128 := verified_hot (by decide +kernel)
private theorem interval71104 : Range fixed 71104 128 := verified_hot (by decide +kernel)
private theorem interval71232 : Range fixed 71232 128 := verified_hot (by decide +kernel)
private theorem interval71360 : Range fixed 71360 128 := verified_hot (by decide +kernel)
private theorem interval71488 : Range fixed 71488 128 := verified_hot (by decide +kernel)
private theorem interval71616 : Range fixed 71616 128 := verified_hot (by decide +kernel)
private theorem interval71744 : Range fixed 71744 128 := verified_hot (by decide +kernel)
private theorem interval71872 : Range fixed 71872 128 := verified_hot (by decide +kernel)

theorem page67 : Range fixed 70976 1024 :=
  (((interval70976.append interval71104).append (interval71232.append interval71360)).append ((interval71488.append interval71616).append (interval71744.append interval71872)))

end Sic4.Anchor.Replay.GraphTrace
