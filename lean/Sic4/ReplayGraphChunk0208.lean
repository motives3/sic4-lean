import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 215361 through 216384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval215360 : Range fixed 215360 128 := verified_hot (by decide +kernel)
private theorem interval215488 : Range fixed 215488 128 := verified_hot (by decide +kernel)
private theorem interval215616 : Range fixed 215616 128 := verified_hot (by decide +kernel)
private theorem interval215744 : Range fixed 215744 128 := verified_hot (by decide +kernel)
private theorem interval215872 : Range fixed 215872 128 := verified_hot (by decide +kernel)
private theorem interval216000 : Range fixed 216000 128 := verified_hot (by decide +kernel)
private theorem interval216128 : Range fixed 216128 128 := verified_hot (by decide +kernel)
private theorem interval216256 : Range fixed 216256 128 := verified_hot (by decide +kernel)

theorem page208 : Range fixed 215360 1024 :=
  (((interval215360.append interval215488).append (interval215616.append interval215744)).append ((interval215872.append interval216000).append (interval216128.append interval216256)))

end Sic4.Anchor.Replay.GraphTrace
