import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 127297 through 128320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval127296 : Range fixed 127296 128 := verified_hot (by decide +kernel)
private theorem interval127424 : Range fixed 127424 128 := verified_hot (by decide +kernel)
private theorem interval127552 : Range fixed 127552 128 := verified_hot (by decide +kernel)
private theorem interval127680 : Range fixed 127680 128 := verified_hot (by decide +kernel)
private theorem interval127808 : Range fixed 127808 128 := verified_hot (by decide +kernel)
private theorem interval127936 : Range fixed 127936 128 := verified_hot (by decide +kernel)
private theorem interval128064 : Range fixed 128064 128 := verified_hot (by decide +kernel)
private theorem interval128192 : Range fixed 128192 128 := verified_hot (by decide +kernel)

theorem page122 : Range fixed 127296 1024 :=
  (((interval127296.append interval127424).append (interval127552.append interval127680)).append ((interval127808.append interval127936).append (interval128064.append interval128192)))

end Sic4.Anchor.Replay.GraphTrace
