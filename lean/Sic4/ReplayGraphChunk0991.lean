import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1017153 through 1018176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1017152 : Range fixed 1017152 128 := verified_hot (by decide +kernel)
private theorem interval1017280 : Range fixed 1017280 128 := verified_hot (by decide +kernel)
private theorem interval1017408 : Range fixed 1017408 128 := verified_hot (by decide +kernel)
private theorem interval1017536 : Range fixed 1017536 128 := verified_hot (by decide +kernel)
private theorem interval1017664 : Range fixed 1017664 128 := verified_hot (by decide +kernel)
private theorem interval1017792 : Range fixed 1017792 128 := verified_hot (by decide +kernel)
private theorem interval1017920 : Range fixed 1017920 128 := verified_hot (by decide +kernel)
private theorem interval1018048 : Range fixed 1018048 128 := verified_hot (by decide +kernel)

theorem page991 : Range fixed 1017152 1024 :=
  (((interval1017152.append interval1017280).append (interval1017408.append interval1017536)).append ((interval1017664.append interval1017792).append (interval1017920.append interval1018048)))

end Sic4.Anchor.Replay.GraphTrace
