import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 808257 through 809280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval808256 : Range fixed 808256 128 := verified_hot (by decide +kernel)
private theorem interval808384 : Range fixed 808384 128 := verified_hot (by decide +kernel)
private theorem interval808512 : Range fixed 808512 128 := verified_hot (by decide +kernel)
private theorem interval808640 : Range fixed 808640 128 := verified_hot (by decide +kernel)
private theorem interval808768 : Range fixed 808768 128 := verified_hot (by decide +kernel)
private theorem interval808896 : Range fixed 808896 128 := verified_hot (by decide +kernel)
private theorem interval809024 : Range fixed 809024 128 := verified_hot (by decide +kernel)
private theorem interval809152 : Range fixed 809152 128 := verified_hot (by decide +kernel)

theorem page787 : Range fixed 808256 1024 :=
  (((interval808256.append interval808384).append (interval808512.append interval808640)).append ((interval808768.append interval808896).append (interval809024.append interval809152)))

end Sic4.Anchor.Replay.GraphTrace
