import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 572737 through 573760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval572736 : Range fixed 572736 128 := verified_hot (by decide +kernel)
private theorem interval572864 : Range fixed 572864 128 := verified_hot (by decide +kernel)
private theorem interval572992 : Range fixed 572992 128 := verified_hot (by decide +kernel)
private theorem interval573120 : Range fixed 573120 128 := verified_hot (by decide +kernel)
private theorem interval573248 : Range fixed 573248 128 := verified_hot (by decide +kernel)
private theorem interval573376 : Range fixed 573376 128 := verified_hot (by decide +kernel)
private theorem interval573504 : Range fixed 573504 128 := verified_hot (by decide +kernel)
private theorem interval573632 : Range fixed 573632 128 := verified_hot (by decide +kernel)

theorem page557 : Range fixed 572736 1024 :=
  (((interval572736.append interval572864).append (interval572992.append interval573120)).append ((interval573248.append interval573376).append (interval573504.append interval573632)))

end Sic4.Anchor.Replay.GraphTrace
