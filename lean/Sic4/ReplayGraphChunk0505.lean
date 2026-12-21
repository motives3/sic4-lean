import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 519489 through 520512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval519488 : Range fixed 519488 128 := verified_hot (by decide +kernel)
private theorem interval519616 : Range fixed 519616 128 := verified_hot (by decide +kernel)
private theorem interval519744 : Range fixed 519744 128 := verified_hot (by decide +kernel)
private theorem interval519872 : Range fixed 519872 128 := verified_hot (by decide +kernel)
private theorem interval520000 : Range fixed 520000 128 := verified_hot (by decide +kernel)
private theorem interval520128 : Range fixed 520128 128 := verified_hot (by decide +kernel)
private theorem interval520256 : Range fixed 520256 128 := verified_hot (by decide +kernel)
private theorem interval520384 : Range fixed 520384 128 := verified_hot (by decide +kernel)

theorem page505 : Range fixed 519488 1024 :=
  (((interval519488.append interval519616).append (interval519744.append interval519872)).append ((interval520000.append interval520128).append (interval520256.append interval520384)))

end Sic4.Anchor.Replay.GraphTrace
