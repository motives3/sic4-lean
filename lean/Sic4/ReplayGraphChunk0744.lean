import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 764225 through 765248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval764224 : Range fixed 764224 128 := verified_hot (by decide +kernel)
private theorem interval764352 : Range fixed 764352 128 := verified_hot (by decide +kernel)
private theorem interval764480 : Range fixed 764480 128 := verified_hot (by decide +kernel)
private theorem interval764608 : Range fixed 764608 128 := verified_hot (by decide +kernel)
private theorem interval764736 : Range fixed 764736 128 := verified_hot (by decide +kernel)
private theorem interval764864 : Range fixed 764864 128 := verified_hot (by decide +kernel)
private theorem interval764992 : Range fixed 764992 128 := verified_hot (by decide +kernel)
private theorem interval765120 : Range fixed 765120 128 := verified_hot (by decide +kernel)

theorem page744 : Range fixed 764224 1024 :=
  (((interval764224.append interval764352).append (interval764480.append interval764608)).append ((interval764736.append interval764864).append (interval764992.append interval765120)))

end Sic4.Anchor.Replay.GraphTrace
