import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 466241 through 467264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval466240 : Range fixed 466240 128 := verified_hot (by decide +kernel)
private theorem interval466368 : Range fixed 466368 128 := verified_hot (by decide +kernel)
private theorem interval466496 : Range fixed 466496 128 := verified_hot (by decide +kernel)
private theorem interval466624 : Range fixed 466624 128 := verified_hot (by decide +kernel)
private theorem interval466752 : Range fixed 466752 128 := verified_hot (by decide +kernel)
private theorem interval466880 : Range fixed 466880 128 := verified_hot (by decide +kernel)
private theorem interval467008 : Range fixed 467008 128 := verified_hot (by decide +kernel)
private theorem interval467136 : Range fixed 467136 128 := verified_hot (by decide +kernel)

theorem page453 : Range fixed 466240 1024 :=
  (((interval466240.append interval466368).append (interval466496.append interval466624)).append ((interval466752.append interval466880).append (interval467008.append interval467136)))

end Sic4.Anchor.Replay.GraphTrace
