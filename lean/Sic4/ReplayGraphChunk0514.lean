import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 528705 through 529728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval528704 : Range fixed 528704 128 := verified_hot (by decide +kernel)
private theorem interval528832 : Range fixed 528832 128 := verified_hot (by decide +kernel)
private theorem interval528960 : Range fixed 528960 128 := verified_hot (by decide +kernel)
private theorem interval529088 : Range fixed 529088 128 := verified_hot (by decide +kernel)
private theorem interval529216 : Range fixed 529216 128 := verified_hot (by decide +kernel)
private theorem interval529344 : Range fixed 529344 128 := verified_hot (by decide +kernel)
private theorem interval529472 : Range fixed 529472 128 := verified_hot (by decide +kernel)
private theorem interval529600 : Range fixed 529600 128 := verified_hot (by decide +kernel)

theorem page514 : Range fixed 528704 1024 :=
  (((interval528704.append interval528832).append (interval528960.append interval529088)).append ((interval529216.append interval529344).append (interval529472.append interval529600)))

end Sic4.Anchor.Replay.GraphTrace
