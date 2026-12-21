import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 983361 through 984384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval983360 : Range fixed 983360 128 := verified_hot (by decide +kernel)
private theorem interval983488 : Range fixed 983488 128 := verified_hot (by decide +kernel)
private theorem interval983616 : Range fixed 983616 128 := verified_hot (by decide +kernel)
private theorem interval983744 : Range fixed 983744 128 := verified_hot (by decide +kernel)
private theorem interval983872 : Range fixed 983872 128 := verified_hot (by decide +kernel)
private theorem interval984000 : Range fixed 984000 128 := verified_hot (by decide +kernel)
private theorem interval984128 : Range fixed 984128 128 := verified_hot (by decide +kernel)
private theorem interval984256 : Range fixed 984256 128 := verified_hot (by decide +kernel)

theorem page958 : Range fixed 983360 1024 :=
  (((interval983360.append interval983488).append (interval983616.append interval983744)).append ((interval983872.append interval984000).append (interval984128.append interval984256)))

end Sic4.Anchor.Replay.GraphTrace
