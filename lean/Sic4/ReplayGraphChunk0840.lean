import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 862529 through 863552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval862528 : Range fixed 862528 128 := verified_hot (by decide +kernel)
private theorem interval862656 : Range fixed 862656 128 := verified_hot (by decide +kernel)
private theorem interval862784 : Range fixed 862784 128 := verified_hot (by decide +kernel)
private theorem interval862912 : Range fixed 862912 128 := verified_hot (by decide +kernel)
private theorem interval863040 : Range fixed 863040 128 := verified_hot (by decide +kernel)
private theorem interval863168 : Range fixed 863168 128 := verified_hot (by decide +kernel)
private theorem interval863296 : Range fixed 863296 128 := verified_hot (by decide +kernel)
private theorem interval863424 : Range fixed 863424 128 := verified_hot (by decide +kernel)

theorem page840 : Range fixed 862528 1024 :=
  (((interval862528.append interval862656).append (interval862784.append interval862912)).append ((interval863040.append interval863168).append (interval863296.append interval863424)))

end Sic4.Anchor.Replay.GraphTrace
