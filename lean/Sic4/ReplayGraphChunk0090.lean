import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 94529 through 95552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval94528 : Range fixed 94528 128 := verified_hot (by decide +kernel)
private theorem interval94656 : Range fixed 94656 128 := verified_hot (by decide +kernel)
private theorem interval94784 : Range fixed 94784 128 := verified_hot (by decide +kernel)
private theorem interval94912 : Range fixed 94912 128 := verified_hot (by decide +kernel)
private theorem interval95040 : Range fixed 95040 128 := verified_hot (by decide +kernel)
private theorem interval95168 : Range fixed 95168 128 := verified_hot (by decide +kernel)
private theorem interval95296 : Range fixed 95296 128 := verified_hot (by decide +kernel)
private theorem interval95424 : Range fixed 95424 128 := verified_hot (by decide +kernel)

theorem page90 : Range fixed 94528 1024 :=
  (((interval94528.append interval94656).append (interval94784.append interval94912)).append ((interval95040.append interval95168).append (interval95296.append interval95424)))

end Sic4.Anchor.Replay.GraphTrace
