import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 188737 through 189760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval188736 : Range fixed 188736 128 := verified_hot (by decide +kernel)
private theorem interval188864 : Range fixed 188864 128 := verified_hot (by decide +kernel)
private theorem interval188992 : Range fixed 188992 128 := verified_hot (by decide +kernel)
private theorem interval189120 : Range fixed 189120 128 := verified_hot (by decide +kernel)
private theorem interval189248 : Range fixed 189248 128 := verified_hot (by decide +kernel)
private theorem interval189376 : Range fixed 189376 128 := verified_hot (by decide +kernel)
private theorem interval189504 : Range fixed 189504 128 := verified_hot (by decide +kernel)
private theorem interval189632 : Range fixed 189632 128 := verified_hot (by decide +kernel)

theorem page182 : Range fixed 188736 1024 :=
  (((interval188736.append interval188864).append (interval188992.append interval189120)).append ((interval189248.append interval189376).append (interval189504.append interval189632)))

end Sic4.Anchor.Replay.GraphTrace
