import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 231745 through 232768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval231744 : Range fixed 231744 128 := verified_hot (by decide +kernel)
private theorem interval231872 : Range fixed 231872 128 := verified_hot (by decide +kernel)
private theorem interval232000 : Range fixed 232000 128 := verified_hot (by decide +kernel)
private theorem interval232128 : Range fixed 232128 128 := verified_hot (by decide +kernel)
private theorem interval232256 : Range fixed 232256 128 := verified_hot (by decide +kernel)
private theorem interval232384 : Range fixed 232384 128 := verified_hot (by decide +kernel)
private theorem interval232512 : Range fixed 232512 128 := verified_hot (by decide +kernel)
private theorem interval232640 : Range fixed 232640 128 := verified_hot (by decide +kernel)

theorem page224 : Range fixed 231744 1024 :=
  (((interval231744.append interval231872).append (interval232000.append interval232128)).append ((interval232256.append interval232384).append (interval232512.append interval232640)))

end Sic4.Anchor.Replay.GraphTrace
