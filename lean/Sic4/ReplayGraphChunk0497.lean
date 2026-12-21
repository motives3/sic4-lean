import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 511297 through 512320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval511296 : Range fixed 511296 128 := verified_hot (by decide +kernel)
private theorem interval511424 : Range fixed 511424 128 := verified_hot (by decide +kernel)
private theorem interval511552 : Range fixed 511552 128 := verified_hot (by decide +kernel)
private theorem interval511680 : Range fixed 511680 128 := verified_hot (by decide +kernel)
private theorem interval511808 : Range fixed 511808 128 := verified_hot (by decide +kernel)
private theorem interval511936 : Range fixed 511936 128 := verified_hot (by decide +kernel)
private theorem interval512064 : Range fixed 512064 128 := verified_hot (by decide +kernel)
private theorem interval512192 : Range fixed 512192 128 := verified_hot (by decide +kernel)

theorem page497 : Range fixed 511296 1024 :=
  (((interval511296.append interval511424).append (interval511552.append interval511680)).append ((interval511808.append interval511936).append (interval512064.append interval512192)))

end Sic4.Anchor.Replay.GraphTrace
