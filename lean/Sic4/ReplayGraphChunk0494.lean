import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 508225 through 509248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval508224 : Range fixed 508224 128 := verified_hot (by decide +kernel)
private theorem interval508352 : Range fixed 508352 128 := verified_hot (by decide +kernel)
private theorem interval508480 : Range fixed 508480 128 := verified_hot (by decide +kernel)
private theorem interval508608 : Range fixed 508608 128 := verified_hot (by decide +kernel)
private theorem interval508736 : Range fixed 508736 128 := verified_hot (by decide +kernel)
private theorem interval508864 : Range fixed 508864 128 := verified_hot (by decide +kernel)
private theorem interval508992 : Range fixed 508992 128 := verified_hot (by decide +kernel)
private theorem interval509120 : Range fixed 509120 128 := verified_hot (by decide +kernel)

theorem page494 : Range fixed 508224 1024 :=
  (((interval508224.append interval508352).append (interval508480.append interval508608)).append ((interval508736.append interval508864).append (interval508992.append interval509120)))

end Sic4.Anchor.Replay.GraphTrace
