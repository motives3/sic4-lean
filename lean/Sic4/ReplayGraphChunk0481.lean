import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 494913 through 495936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval494912 : Range fixed 494912 128 := verified_hot (by decide +kernel)
private theorem interval495040 : Range fixed 495040 128 := verified_hot (by decide +kernel)
private theorem interval495168 : Range fixed 495168 128 := verified_hot (by decide +kernel)
private theorem interval495296 : Range fixed 495296 128 := verified_hot (by decide +kernel)
private theorem interval495424 : Range fixed 495424 128 := verified_hot (by decide +kernel)
private theorem interval495552 : Range fixed 495552 128 := verified_hot (by decide +kernel)
private theorem interval495680 : Range fixed 495680 128 := verified_hot (by decide +kernel)
private theorem interval495808 : Range fixed 495808 128 := verified_hot (by decide +kernel)

theorem page481 : Range fixed 494912 1024 :=
  (((interval494912.append interval495040).append (interval495168.append interval495296)).append ((interval495424.append interval495552).append (interval495680.append interval495808)))

end Sic4.Anchor.Replay.GraphTrace
