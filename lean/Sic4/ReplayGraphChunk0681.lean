import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 699713 through 700736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval699712 : Range fixed 699712 128 := verified_hot (by decide +kernel)
private theorem interval699840 : Range fixed 699840 128 := verified_hot (by decide +kernel)
private theorem interval699968 : Range fixed 699968 128 := verified_hot (by decide +kernel)
private theorem interval700096 : Range fixed 700096 128 := verified_hot (by decide +kernel)
private theorem interval700224 : Range fixed 700224 128 := verified_hot (by decide +kernel)
private theorem interval700352 : Range fixed 700352 128 := verified_hot (by decide +kernel)
private theorem interval700480 : Range fixed 700480 128 := verified_hot (by decide +kernel)
private theorem interval700608 : Range fixed 700608 128 := verified_hot (by decide +kernel)

theorem page681 : Range fixed 699712 1024 :=
  (((interval699712.append interval699840).append (interval699968.append interval700096)).append ((interval700224.append interval700352).append (interval700480.append interval700608)))

end Sic4.Anchor.Replay.GraphTrace
