import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 360769 through 361792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval360768 : Range fixed 360768 128 := verified_hot (by decide +kernel)
private theorem interval360896 : Range fixed 360896 128 := verified_hot (by decide +kernel)
private theorem interval361024 : Range fixed 361024 128 := verified_hot (by decide +kernel)
private theorem interval361152 : Range fixed 361152 128 := verified_hot (by decide +kernel)
private theorem interval361280 : Range fixed 361280 128 := verified_hot (by decide +kernel)
private theorem interval361408 : Range fixed 361408 128 := verified_hot (by decide +kernel)
private theorem interval361536 : Range fixed 361536 128 := verified_hot (by decide +kernel)
private theorem interval361664 : Range fixed 361664 128 := verified_hot (by decide +kernel)

theorem page350 : Range fixed 360768 1024 :=
  (((interval360768.append interval360896).append (interval361024.append interval361152)).append ((interval361280.append interval361408).append (interval361536.append interval361664)))

end Sic4.Anchor.Replay.GraphTrace
