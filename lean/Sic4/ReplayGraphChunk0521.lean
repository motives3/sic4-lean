import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 535873 through 536896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval535872 : Range fixed 535872 128 := verified_hot (by decide +kernel)
private theorem interval536000 : Range fixed 536000 128 := verified_hot (by decide +kernel)
private theorem interval536128 : Range fixed 536128 128 := verified_hot (by decide +kernel)
private theorem interval536256 : Range fixed 536256 128 := verified_hot (by decide +kernel)
private theorem interval536384 : Range fixed 536384 128 := verified_hot (by decide +kernel)
private theorem interval536512 : Range fixed 536512 128 := verified_hot (by decide +kernel)
private theorem interval536640 : Range fixed 536640 128 := verified_hot (by decide +kernel)
private theorem interval536768 : Range fixed 536768 128 := verified_hot (by decide +kernel)

theorem page521 : Range fixed 535872 1024 :=
  (((interval535872.append interval536000).append (interval536128.append interval536256)).append ((interval536384.append interval536512).append (interval536640.append interval536768)))

end Sic4.Anchor.Replay.GraphTrace
