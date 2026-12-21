import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 400705 through 401728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval400704 : Range fixed 400704 128 := verified_hot (by decide +kernel)
private theorem interval400832 : Range fixed 400832 128 := verified_hot (by decide +kernel)
private theorem interval400960 : Range fixed 400960 128 := verified_hot (by decide +kernel)
private theorem interval401088 : Range fixed 401088 128 := verified_hot (by decide +kernel)
private theorem interval401216 : Range fixed 401216 128 := verified_hot (by decide +kernel)
private theorem interval401344 : Range fixed 401344 128 := verified_hot (by decide +kernel)
private theorem interval401472 : Range fixed 401472 128 := verified_hot (by decide +kernel)
private theorem interval401600 : Range fixed 401600 128 := verified_hot (by decide +kernel)

theorem page389 : Range fixed 400704 1024 :=
  (((interval400704.append interval400832).append (interval400960.append interval401088)).append ((interval401216.append interval401344).append (interval401472.append interval401600)))

end Sic4.Anchor.Replay.GraphTrace
