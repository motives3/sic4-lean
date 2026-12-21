import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 632129 through 633152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval632128 : Range fixed 632128 128 := verified_hot (by decide +kernel)
private theorem interval632256 : Range fixed 632256 128 := verified_hot (by decide +kernel)
private theorem interval632384 : Range fixed 632384 128 := verified_hot (by decide +kernel)
private theorem interval632512 : Range fixed 632512 128 := verified_hot (by decide +kernel)
private theorem interval632640 : Range fixed 632640 128 := verified_hot (by decide +kernel)
private theorem interval632768 : Range fixed 632768 128 := verified_hot (by decide +kernel)
private theorem interval632896 : Range fixed 632896 128 := verified_hot (by decide +kernel)
private theorem interval633024 : Range fixed 633024 128 := verified_hot (by decide +kernel)

theorem page615 : Range fixed 632128 1024 :=
  (((interval632128.append interval632256).append (interval632384.append interval632512)).append ((interval632640.append interval632768).append (interval632896.append interval633024)))

end Sic4.Anchor.Replay.GraphTrace
