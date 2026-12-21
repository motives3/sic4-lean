import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 175425 through 176448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval175424 : Range fixed 175424 128 := verified_hot (by decide +kernel)
private theorem interval175552 : Range fixed 175552 128 := verified_hot (by decide +kernel)
private theorem interval175680 : Range fixed 175680 128 := verified_hot (by decide +kernel)
private theorem interval175808 : Range fixed 175808 128 := verified_hot (by decide +kernel)
private theorem interval175936 : Range fixed 175936 128 := verified_hot (by decide +kernel)
private theorem interval176064 : Range fixed 176064 128 := verified_hot (by decide +kernel)
private theorem interval176192 : Range fixed 176192 128 := verified_hot (by decide +kernel)
private theorem interval176320 : Range fixed 176320 128 := verified_hot (by decide +kernel)

theorem page169 : Range fixed 175424 1024 :=
  (((interval175424.append interval175552).append (interval175680.append interval175808)).append ((interval175936.append interval176064).append (interval176192.append interval176320)))

end Sic4.Anchor.Replay.GraphTrace
