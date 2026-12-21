import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 107841 through 108864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval107840 : Range fixed 107840 128 := verified_hot (by decide +kernel)
private theorem interval107968 : Range fixed 107968 128 := verified_hot (by decide +kernel)
private theorem interval108096 : Range fixed 108096 128 := verified_hot (by decide +kernel)
private theorem interval108224 : Range fixed 108224 128 := verified_hot (by decide +kernel)
private theorem interval108352 : Range fixed 108352 128 := verified_hot (by decide +kernel)
private theorem interval108480 : Range fixed 108480 128 := verified_hot (by decide +kernel)
private theorem interval108608 : Range fixed 108608 128 := verified_hot (by decide +kernel)
private theorem interval108736 : Range fixed 108736 128 := verified_hot (by decide +kernel)

theorem page103 : Range fixed 107840 1024 :=
  (((interval107840.append interval107968).append (interval108096.append interval108224)).append ((interval108352.append interval108480).append (interval108608.append interval108736)))

end Sic4.Anchor.Replay.GraphTrace
