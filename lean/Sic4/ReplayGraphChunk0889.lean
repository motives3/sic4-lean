import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 912705 through 913728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval912704 : Range fixed 912704 128 := verified_hot (by decide +kernel)
private theorem interval912832 : Range fixed 912832 128 := verified_hot (by decide +kernel)
private theorem interval912960 : Range fixed 912960 128 := verified_hot (by decide +kernel)
private theorem interval913088 : Range fixed 913088 128 := verified_hot (by decide +kernel)
private theorem interval913216 : Range fixed 913216 128 := verified_hot (by decide +kernel)
private theorem interval913344 : Range fixed 913344 128 := verified_hot (by decide +kernel)
private theorem interval913472 : Range fixed 913472 128 := verified_hot (by decide +kernel)
private theorem interval913600 : Range fixed 913600 128 := verified_hot (by decide +kernel)

theorem page889 : Range fixed 912704 1024 :=
  (((interval912704.append interval912832).append (interval912960.append interval913088)).append ((interval913216.append interval913344).append (interval913472.append interval913600)))

end Sic4.Anchor.Replay.GraphTrace
