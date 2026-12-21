import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 331073 through 332096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval331072 : Range fixed 331072 128 := verified_hot (by decide +kernel)
private theorem interval331200 : Range fixed 331200 128 := verified_hot (by decide +kernel)
private theorem interval331328 : Range fixed 331328 128 := verified_hot (by decide +kernel)
private theorem interval331456 : Range fixed 331456 128 := verified_hot (by decide +kernel)
private theorem interval331584 : Range fixed 331584 128 := verified_hot (by decide +kernel)
private theorem interval331712 : Range fixed 331712 128 := verified_hot (by decide +kernel)
private theorem interval331840 : Range fixed 331840 128 := verified_hot (by decide +kernel)
private theorem interval331968 : Range fixed 331968 128 := verified_hot (by decide +kernel)

theorem page321 : Range fixed 331072 1024 :=
  (((interval331072.append interval331200).append (interval331328.append interval331456)).append ((interval331584.append interval331712).append (interval331840.append interval331968)))

end Sic4.Anchor.Replay.GraphTrace
