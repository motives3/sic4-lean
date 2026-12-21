import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 533825 through 534848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval533824 : Range fixed 533824 128 := verified_hot (by decide +kernel)
private theorem interval533952 : Range fixed 533952 128 := verified_hot (by decide +kernel)
private theorem interval534080 : Range fixed 534080 128 := verified_hot (by decide +kernel)
private theorem interval534208 : Range fixed 534208 128 := verified_hot (by decide +kernel)
private theorem interval534336 : Range fixed 534336 128 := verified_hot (by decide +kernel)
private theorem interval534464 : Range fixed 534464 128 := verified_hot (by decide +kernel)
private theorem interval534592 : Range fixed 534592 128 := verified_hot (by decide +kernel)
private theorem interval534720 : Range fixed 534720 128 := verified_hot (by decide +kernel)

theorem page519 : Range fixed 533824 1024 :=
  (((interval533824.append interval533952).append (interval534080.append interval534208)).append ((interval534336.append interval534464).append (interval534592.append interval534720)))

end Sic4.Anchor.Replay.GraphTrace
