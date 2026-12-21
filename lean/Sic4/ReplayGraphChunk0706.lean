import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 725313 through 726336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval725312 : Range fixed 725312 128 := verified_hot (by decide +kernel)
private theorem interval725440 : Range fixed 725440 128 := verified_hot (by decide +kernel)
private theorem interval725568 : Range fixed 725568 128 := verified_hot (by decide +kernel)
private theorem interval725696 : Range fixed 725696 128 := verified_hot (by decide +kernel)
private theorem interval725824 : Range fixed 725824 128 := verified_hot (by decide +kernel)
private theorem interval725952 : Range fixed 725952 128 := verified_hot (by decide +kernel)
private theorem interval726080 : Range fixed 726080 128 := verified_hot (by decide +kernel)
private theorem interval726208 : Range fixed 726208 128 := verified_hot (by decide +kernel)

theorem page706 : Range fixed 725312 1024 :=
  (((interval725312.append interval725440).append (interval725568.append interval725696)).append ((interval725824.append interval725952).append (interval726080.append interval726208)))

end Sic4.Anchor.Replay.GraphTrace
