import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 248129 through 249152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval248128 : Range fixed 248128 128 := verified_hot (by decide +kernel)
private theorem interval248256 : Range fixed 248256 128 := verified_hot (by decide +kernel)
private theorem interval248384 : Range fixed 248384 128 := verified_hot (by decide +kernel)
private theorem interval248512 : Range fixed 248512 128 := verified_hot (by decide +kernel)
private theorem interval248640 : Range fixed 248640 128 := verified_hot (by decide +kernel)
private theorem interval248768 : Range fixed 248768 128 := verified_hot (by decide +kernel)
private theorem interval248896 : Range fixed 248896 128 := verified_hot (by decide +kernel)
private theorem interval249024 : Range fixed 249024 128 := verified_hot (by decide +kernel)

theorem page240 : Range fixed 248128 1024 :=
  (((interval248128.append interval248256).append (interval248384.append interval248512)).append ((interval248640.append interval248768).append (interval248896.append interval249024)))

end Sic4.Anchor.Replay.GraphTrace
