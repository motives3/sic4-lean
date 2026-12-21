import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 949569 through 950592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval949568 : Range fixed 949568 128 := verified_hot (by decide +kernel)
private theorem interval949696 : Range fixed 949696 128 := verified_hot (by decide +kernel)
private theorem interval949824 : Range fixed 949824 128 := verified_hot (by decide +kernel)
private theorem interval949952 : Range fixed 949952 128 := verified_hot (by decide +kernel)
private theorem interval950080 : Range fixed 950080 128 := verified_hot (by decide +kernel)
private theorem interval950208 : Range fixed 950208 128 := verified_hot (by decide +kernel)
private theorem interval950336 : Range fixed 950336 128 := verified_hot (by decide +kernel)
private theorem interval950464 : Range fixed 950464 128 := verified_hot (by decide +kernel)

theorem page925 : Range fixed 949568 1024 :=
  (((interval949568.append interval949696).append (interval949824.append interval949952)).append ((interval950080.append interval950208).append (interval950336.append interval950464)))

end Sic4.Anchor.Replay.GraphTrace
