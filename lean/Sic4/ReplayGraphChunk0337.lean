import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 347457 through 348480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval347456 : Range fixed 347456 128 := verified_hot (by decide +kernel)
private theorem interval347584 : Range fixed 347584 128 := verified_hot (by decide +kernel)
private theorem interval347712 : Range fixed 347712 128 := verified_hot (by decide +kernel)
private theorem interval347840 : Range fixed 347840 128 := verified_hot (by decide +kernel)
private theorem interval347968 : Range fixed 347968 128 := verified_hot (by decide +kernel)
private theorem interval348096 : Range fixed 348096 128 := verified_hot (by decide +kernel)
private theorem interval348224 : Range fixed 348224 128 := verified_hot (by decide +kernel)
private theorem interval348352 : Range fixed 348352 128 := verified_hot (by decide +kernel)

theorem page337 : Range fixed 347456 1024 :=
  (((interval347456.append interval347584).append (interval347712.append interval347840)).append ((interval347968.append interval348096).append (interval348224.append interval348352)))

end Sic4.Anchor.Replay.GraphTrace
