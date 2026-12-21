import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 433473 through 434496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval433472 : Range fixed 433472 128 := verified_hot (by decide +kernel)
private theorem interval433600 : Range fixed 433600 128 := verified_hot (by decide +kernel)
private theorem interval433728 : Range fixed 433728 128 := verified_hot (by decide +kernel)
private theorem interval433856 : Range fixed 433856 128 := verified_hot (by decide +kernel)
private theorem interval433984 : Range fixed 433984 128 := verified_hot (by decide +kernel)
private theorem interval434112 : Range fixed 434112 128 := verified_hot (by decide +kernel)
private theorem interval434240 : Range fixed 434240 128 := verified_hot (by decide +kernel)
private theorem interval434368 : Range fixed 434368 128 := verified_hot (by decide +kernel)

theorem page421 : Range fixed 433472 1024 :=
  (((interval433472.append interval433600).append (interval433728.append interval433856)).append ((interval433984.append interval434112).append (interval434240.append interval434368)))

end Sic4.Anchor.Replay.GraphTrace
