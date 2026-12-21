import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 111937 through 112960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval111936 : Range fixed 111936 128 := verified_hot (by decide +kernel)
private theorem interval112064 : Range fixed 112064 128 := verified_hot (by decide +kernel)
private theorem interval112192 : Range fixed 112192 128 := verified_hot (by decide +kernel)
private theorem interval112320 : Range fixed 112320 128 := verified_hot (by decide +kernel)
private theorem interval112448 : Range fixed 112448 128 := verified_hot (by decide +kernel)
private theorem interval112576 : Range fixed 112576 128 := verified_hot (by decide +kernel)
private theorem interval112704 : Range fixed 112704 128 := verified_hot (by decide +kernel)
private theorem interval112832 : Range fixed 112832 128 := verified_hot (by decide +kernel)

theorem page107 : Range fixed 111936 1024 :=
  (((interval111936.append interval112064).append (interval112192.append interval112320)).append ((interval112448.append interval112576).append (interval112704.append interval112832)))

end Sic4.Anchor.Replay.GraphTrace
