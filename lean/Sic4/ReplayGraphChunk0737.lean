import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 757057 through 758080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval757056 : Range fixed 757056 128 := verified_hot (by decide +kernel)
private theorem interval757184 : Range fixed 757184 128 := verified_hot (by decide +kernel)
private theorem interval757312 : Range fixed 757312 128 := verified_hot (by decide +kernel)
private theorem interval757440 : Range fixed 757440 128 := verified_hot (by decide +kernel)
private theorem interval757568 : Range fixed 757568 128 := verified_hot (by decide +kernel)
private theorem interval757696 : Range fixed 757696 128 := verified_hot (by decide +kernel)
private theorem interval757824 : Range fixed 757824 128 := verified_hot (by decide +kernel)
private theorem interval757952 : Range fixed 757952 128 := verified_hot (by decide +kernel)

theorem page737 : Range fixed 757056 1024 :=
  (((interval757056.append interval757184).append (interval757312.append interval757440)).append ((interval757568.append interval757696).append (interval757824.append interval757952)))

end Sic4.Anchor.Replay.GraphTrace
