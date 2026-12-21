import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 767297 through 768320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval767296 : Range fixed 767296 128 := verified_hot (by decide +kernel)
private theorem interval767424 : Range fixed 767424 128 := verified_hot (by decide +kernel)
private theorem interval767552 : Range fixed 767552 128 := verified_hot (by decide +kernel)
private theorem interval767680 : Range fixed 767680 128 := verified_hot (by decide +kernel)
private theorem interval767808 : Range fixed 767808 128 := verified_hot (by decide +kernel)
private theorem interval767936 : Range fixed 767936 128 := verified_hot (by decide +kernel)
private theorem interval768064 : Range fixed 768064 128 := verified_hot (by decide +kernel)
private theorem interval768192 : Range fixed 768192 128 := verified_hot (by decide +kernel)

theorem page747 : Range fixed 767296 1024 :=
  (((interval767296.append interval767424).append (interval767552.append interval767680)).append ((interval767808.append interval767936).append (interval768064.append interval768192)))

end Sic4.Anchor.Replay.GraphTrace
