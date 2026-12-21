import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 858433 through 859456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval858432 : Range fixed 858432 128 := verified_hot (by decide +kernel)
private theorem interval858560 : Range fixed 858560 128 := verified_hot (by decide +kernel)
private theorem interval858688 : Range fixed 858688 128 := verified_hot (by decide +kernel)
private theorem interval858816 : Range fixed 858816 128 := verified_hot (by decide +kernel)
private theorem interval858944 : Range fixed 858944 128 := verified_hot (by decide +kernel)
private theorem interval859072 : Range fixed 859072 128 := verified_hot (by decide +kernel)
private theorem interval859200 : Range fixed 859200 128 := verified_hot (by decide +kernel)
private theorem interval859328 : Range fixed 859328 128 := verified_hot (by decide +kernel)

theorem page836 : Range fixed 858432 1024 :=
  (((interval858432.append interval858560).append (interval858688.append interval858816)).append ((interval858944.append interval859072).append (interval859200.append interval859328)))

end Sic4.Anchor.Replay.GraphTrace
