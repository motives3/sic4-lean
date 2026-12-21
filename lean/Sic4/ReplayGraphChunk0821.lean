import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 843073 through 844096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval843072 : Range fixed 843072 128 := verified_hot (by decide +kernel)
private theorem interval843200 : Range fixed 843200 128 := verified_hot (by decide +kernel)
private theorem interval843328 : Range fixed 843328 128 := verified_hot (by decide +kernel)
private theorem interval843456 : Range fixed 843456 128 := verified_hot (by decide +kernel)
private theorem interval843584 : Range fixed 843584 128 := verified_hot (by decide +kernel)
private theorem interval843712 : Range fixed 843712 128 := verified_hot (by decide +kernel)
private theorem interval843840 : Range fixed 843840 128 := verified_hot (by decide +kernel)
private theorem interval843968 : Range fixed 843968 128 := verified_hot (by decide +kernel)

theorem page821 : Range fixed 843072 1024 :=
  (((interval843072.append interval843200).append (interval843328.append interval843456)).append ((interval843584.append interval843712).append (interval843840.append interval843968)))

end Sic4.Anchor.Replay.GraphTrace
