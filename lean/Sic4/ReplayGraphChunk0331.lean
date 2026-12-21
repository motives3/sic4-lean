import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 341313 through 342336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval341312 : Range fixed 341312 128 := verified_hot (by decide +kernel)
private theorem interval341440 : Range fixed 341440 128 := verified_hot (by decide +kernel)
private theorem interval341568 : Range fixed 341568 128 := verified_hot (by decide +kernel)
private theorem interval341696 : Range fixed 341696 128 := verified_hot (by decide +kernel)
private theorem interval341824 : Range fixed 341824 128 := verified_hot (by decide +kernel)
private theorem interval341952 : Range fixed 341952 128 := verified_hot (by decide +kernel)
private theorem interval342080 : Range fixed 342080 128 := verified_hot (by decide +kernel)
private theorem interval342208 : Range fixed 342208 128 := verified_hot (by decide +kernel)

theorem page331 : Range fixed 341312 1024 :=
  (((interval341312.append interval341440).append (interval341568.append interval341696)).append ((interval341824.append interval341952).append (interval342080.append interval342208)))

end Sic4.Anchor.Replay.GraphTrace
