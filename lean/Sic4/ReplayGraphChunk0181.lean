import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 187713 through 188736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval187712 : Range fixed 187712 128 := verified_hot (by decide +kernel)
private theorem interval187840 : Range fixed 187840 128 := verified_hot (by decide +kernel)
private theorem interval187968 : Range fixed 187968 128 := verified_hot (by decide +kernel)
private theorem interval188096 : Range fixed 188096 128 := verified_hot (by decide +kernel)
private theorem interval188224 : Range fixed 188224 128 := verified_hot (by decide +kernel)
private theorem interval188352 : Range fixed 188352 128 := verified_hot (by decide +kernel)
private theorem interval188480 : Range fixed 188480 128 := verified_hot (by decide +kernel)
private theorem interval188608 : Range fixed 188608 128 := verified_hot (by decide +kernel)

theorem page181 : Range fixed 187712 1024 :=
  (((interval187712.append interval187840).append (interval187968.append interval188096)).append ((interval188224.append interval188352).append (interval188480.append interval188608)))

end Sic4.Anchor.Replay.GraphTrace
