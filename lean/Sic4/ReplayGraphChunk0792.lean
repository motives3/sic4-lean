import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 813377 through 814400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval813376 : Range fixed 813376 128 := verified_hot (by decide +kernel)
private theorem interval813504 : Range fixed 813504 128 := verified_hot (by decide +kernel)
private theorem interval813632 : Range fixed 813632 128 := verified_hot (by decide +kernel)
private theorem interval813760 : Range fixed 813760 128 := verified_hot (by decide +kernel)
private theorem interval813888 : Range fixed 813888 128 := verified_hot (by decide +kernel)
private theorem interval814016 : Range fixed 814016 128 := verified_hot (by decide +kernel)
private theorem interval814144 : Range fixed 814144 128 := verified_hot (by decide +kernel)
private theorem interval814272 : Range fixed 814272 128 := verified_hot (by decide +kernel)

theorem page792 : Range fixed 813376 1024 :=
  (((interval813376.append interval813504).append (interval813632.append interval813760)).append ((interval813888.append interval814016).append (interval814144.append interval814272)))

end Sic4.Anchor.Replay.GraphTrace
