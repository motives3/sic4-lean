import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 120129 through 121152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval120128 : Range fixed 120128 128 := verified_hot (by decide +kernel)
private theorem interval120256 : Range fixed 120256 128 := verified_hot (by decide +kernel)
private theorem interval120384 : Range fixed 120384 128 := verified_hot (by decide +kernel)
private theorem interval120512 : Range fixed 120512 128 := verified_hot (by decide +kernel)
private theorem interval120640 : Range fixed 120640 128 := verified_hot (by decide +kernel)
private theorem interval120768 : Range fixed 120768 128 := verified_hot (by decide +kernel)
private theorem interval120896 : Range fixed 120896 128 := verified_hot (by decide +kernel)
private theorem interval121024 : Range fixed 121024 128 := verified_hot (by decide +kernel)

theorem page115 : Range fixed 120128 1024 :=
  (((interval120128.append interval120256).append (interval120384.append interval120512)).append ((interval120640.append interval120768).append (interval120896.append interval121024)))

end Sic4.Anchor.Replay.GraphTrace
