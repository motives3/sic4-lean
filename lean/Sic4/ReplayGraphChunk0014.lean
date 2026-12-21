import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 16705 through 17728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval16704 : Range fixed 16704 128 := verified_hot (by decide +kernel)
private theorem interval16832 : Range fixed 16832 128 := verified_hot (by decide +kernel)
private theorem interval16960 : Range fixed 16960 128 := verified_hot (by decide +kernel)
private theorem interval17088 : Range fixed 17088 128 := verified_hot (by decide +kernel)
private theorem interval17216 : Range fixed 17216 128 := verified_hot (by decide +kernel)
private theorem interval17344 : Range fixed 17344 128 := verified_hot (by decide +kernel)
private theorem interval17472 : Range fixed 17472 128 := verified_hot (by decide +kernel)
private theorem interval17600 : Range fixed 17600 128 := verified_hot (by decide +kernel)

theorem page14 : Range fixed 16704 1024 :=
  (((interval16704.append interval16832).append (interval16960.append interval17088)).append ((interval17216.append interval17344).append (interval17472.append interval17600)))

end Sic4.Anchor.Replay.GraphTrace
