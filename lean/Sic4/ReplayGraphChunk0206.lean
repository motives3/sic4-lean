import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 213313 through 214336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval213312 : Range fixed 213312 128 := verified_hot (by decide +kernel)
private theorem interval213440 : Range fixed 213440 128 := verified_hot (by decide +kernel)
private theorem interval213568 : Range fixed 213568 128 := verified_hot (by decide +kernel)
private theorem interval213696 : Range fixed 213696 128 := verified_hot (by decide +kernel)
private theorem interval213824 : Range fixed 213824 128 := verified_hot (by decide +kernel)
private theorem interval213952 : Range fixed 213952 128 := verified_hot (by decide +kernel)
private theorem interval214080 : Range fixed 214080 128 := verified_hot (by decide +kernel)
private theorem interval214208 : Range fixed 214208 128 := verified_hot (by decide +kernel)

theorem page206 : Range fixed 213312 1024 :=
  (((interval213312.append interval213440).append (interval213568.append interval213696)).append ((interval213824.append interval213952).append (interval214080.append interval214208)))

end Sic4.Anchor.Replay.GraphTrace
