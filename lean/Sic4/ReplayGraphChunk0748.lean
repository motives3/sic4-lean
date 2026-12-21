import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 768321 through 769344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval768320 : Range fixed 768320 128 := verified_hot (by decide +kernel)
private theorem interval768448 : Range fixed 768448 128 := verified_hot (by decide +kernel)
private theorem interval768576 : Range fixed 768576 128 := verified_hot (by decide +kernel)
private theorem interval768704 : Range fixed 768704 128 := verified_hot (by decide +kernel)
private theorem interval768832 : Range fixed 768832 128 := verified_hot (by decide +kernel)
private theorem interval768960 : Range fixed 768960 128 := verified_hot (by decide +kernel)
private theorem interval769088 : Range fixed 769088 128 := verified_hot (by decide +kernel)
private theorem interval769216 : Range fixed 769216 128 := verified_hot (by decide +kernel)

theorem page748 : Range fixed 768320 1024 :=
  (((interval768320.append interval768448).append (interval768576.append interval768704)).append ((interval768832.append interval768960).append (interval769088.append interval769216)))

end Sic4.Anchor.Replay.GraphTrace
