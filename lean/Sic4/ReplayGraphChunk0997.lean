import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1023297 through 1024320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1023296 : Range fixed 1023296 128 := verified_hot (by decide +kernel)
private theorem interval1023424 : Range fixed 1023424 128 := verified_hot (by decide +kernel)
private theorem interval1023552 : Range fixed 1023552 128 := verified_hot (by decide +kernel)
private theorem interval1023680 : Range fixed 1023680 128 := verified_hot (by decide +kernel)
private theorem interval1023808 : Range fixed 1023808 128 := verified_hot (by decide +kernel)
private theorem interval1023936 : Range fixed 1023936 128 := verified_hot (by decide +kernel)
private theorem interval1024064 : Range fixed 1024064 128 := verified_hot (by decide +kernel)
private theorem interval1024192 : Range fixed 1024192 128 := verified_hot (by decide +kernel)

theorem page997 : Range fixed 1023296 1024 :=
  (((interval1023296.append interval1023424).append (interval1023552.append interval1023680)).append ((interval1023808.append interval1023936).append (interval1024064.append interval1024192)))

end Sic4.Anchor.Replay.GraphTrace
