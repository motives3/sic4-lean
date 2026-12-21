import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 784705 through 785728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval784704 : Range fixed 784704 128 := verified_hot (by decide +kernel)
private theorem interval784832 : Range fixed 784832 128 := verified_hot (by decide +kernel)
private theorem interval784960 : Range fixed 784960 128 := verified_hot (by decide +kernel)
private theorem interval785088 : Range fixed 785088 128 := verified_hot (by decide +kernel)
private theorem interval785216 : Range fixed 785216 128 := verified_hot (by decide +kernel)
private theorem interval785344 : Range fixed 785344 128 := verified_hot (by decide +kernel)
private theorem interval785472 : Range fixed 785472 128 := verified_hot (by decide +kernel)
private theorem interval785600 : Range fixed 785600 128 := verified_hot (by decide +kernel)

theorem page764 : Range fixed 784704 1024 :=
  (((interval784704.append interval784832).append (interval784960.append interval785088)).append ((interval785216.append interval785344).append (interval785472.append interval785600)))

end Sic4.Anchor.Replay.GraphTrace
