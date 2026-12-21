import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 448833 through 449856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval448832 : Range fixed 448832 128 := verified_hot (by decide +kernel)
private theorem interval448960 : Range fixed 448960 128 := verified_hot (by decide +kernel)
private theorem interval449088 : Range fixed 449088 128 := verified_hot (by decide +kernel)
private theorem interval449216 : Range fixed 449216 128 := verified_hot (by decide +kernel)
private theorem interval449344 : Range fixed 449344 128 := verified_hot (by decide +kernel)
private theorem interval449472 : Range fixed 449472 128 := verified_hot (by decide +kernel)
private theorem interval449600 : Range fixed 449600 128 := verified_hot (by decide +kernel)
private theorem interval449728 : Range fixed 449728 128 := verified_hot (by decide +kernel)

theorem page436 : Range fixed 448832 1024 :=
  (((interval448832.append interval448960).append (interval449088.append interval449216)).append ((interval449344.append interval449472).append (interval449600.append interval449728)))

end Sic4.Anchor.Replay.GraphTrace
