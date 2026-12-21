import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 383297 through 384320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval383296 : Range fixed 383296 128 := verified_hot (by decide +kernel)
private theorem interval383424 : Range fixed 383424 128 := verified_hot (by decide +kernel)
private theorem interval383552 : Range fixed 383552 128 := verified_hot (by decide +kernel)
private theorem interval383680 : Range fixed 383680 128 := verified_hot (by decide +kernel)
private theorem interval383808 : Range fixed 383808 128 := verified_hot (by decide +kernel)
private theorem interval383936 : Range fixed 383936 128 := verified_hot (by decide +kernel)
private theorem interval384064 : Range fixed 384064 128 := verified_hot (by decide +kernel)
private theorem interval384192 : Range fixed 384192 128 := verified_hot (by decide +kernel)

theorem page372 : Range fixed 383296 1024 :=
  (((interval383296.append interval383424).append (interval383552.append interval383680)).append ((interval383808.append interval383936).append (interval384064.append interval384192)))

end Sic4.Anchor.Replay.GraphTrace
