import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 252225 through 253248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval252224 : Range fixed 252224 128 := verified_hot (by decide +kernel)
private theorem interval252352 : Range fixed 252352 128 := verified_hot (by decide +kernel)
private theorem interval252480 : Range fixed 252480 128 := verified_hot (by decide +kernel)
private theorem interval252608 : Range fixed 252608 128 := verified_hot (by decide +kernel)
private theorem interval252736 : Range fixed 252736 128 := verified_hot (by decide +kernel)
private theorem interval252864 : Range fixed 252864 128 := verified_hot (by decide +kernel)
private theorem interval252992 : Range fixed 252992 128 := verified_hot (by decide +kernel)
private theorem interval253120 : Range fixed 253120 128 := verified_hot (by decide +kernel)

theorem page244 : Range fixed 252224 1024 :=
  (((interval252224.append interval252352).append (interval252480.append interval252608)).append ((interval252736.append interval252864).append (interval252992.append interval253120)))

end Sic4.Anchor.Replay.GraphTrace
