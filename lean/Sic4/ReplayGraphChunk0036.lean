import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 39233 through 40256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval39232 : Range fixed 39232 128 := verified_hot (by decide +kernel)
private theorem interval39360 : Range fixed 39360 128 := verified_hot (by decide +kernel)
private theorem interval39488 : Range fixed 39488 128 := verified_hot (by decide +kernel)
private theorem interval39616 : Range fixed 39616 128 := verified_hot (by decide +kernel)
private theorem interval39744 : Range fixed 39744 128 := verified_hot (by decide +kernel)
private theorem interval39872 : Range fixed 39872 128 := verified_hot (by decide +kernel)
private theorem interval40000 : Range fixed 40000 128 := verified_hot (by decide +kernel)
private theorem interval40128 : Range fixed 40128 128 := verified_hot (by decide +kernel)

theorem page36 : Range fixed 39232 1024 :=
  (((interval39232.append interval39360).append (interval39488.append interval39616)).append ((interval39744.append interval39872).append (interval40000.append interval40128)))

end Sic4.Anchor.Replay.GraphTrace
