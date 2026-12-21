import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 588097 through 589120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval588096 : Range fixed 588096 128 := verified_hot (by decide +kernel)
private theorem interval588224 : Range fixed 588224 128 := verified_hot (by decide +kernel)
private theorem interval588352 : Range fixed 588352 128 := verified_hot (by decide +kernel)
private theorem interval588480 : Range fixed 588480 128 := verified_hot (by decide +kernel)
private theorem interval588608 : Range fixed 588608 128 := verified_hot (by decide +kernel)
private theorem interval588736 : Range fixed 588736 128 := verified_hot (by decide +kernel)
private theorem interval588864 : Range fixed 588864 128 := verified_hot (by decide +kernel)
private theorem interval588992 : Range fixed 588992 128 := verified_hot (by decide +kernel)

theorem page572 : Range fixed 588096 1024 :=
  (((interval588096.append interval588224).append (interval588352.append interval588480)).append ((interval588608.append interval588736).append (interval588864.append interval588992)))

end Sic4.Anchor.Replay.GraphTrace
