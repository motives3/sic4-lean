import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 214337 through 215360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval214336 : Range fixed 214336 128 := verified_hot (by decide +kernel)
private theorem interval214464 : Range fixed 214464 128 := verified_hot (by decide +kernel)
private theorem interval214592 : Range fixed 214592 128 := verified_hot (by decide +kernel)
private theorem interval214720 : Range fixed 214720 128 := verified_hot (by decide +kernel)
private theorem interval214848 : Range fixed 214848 128 := verified_hot (by decide +kernel)
private theorem interval214976 : Range fixed 214976 128 := verified_hot (by decide +kernel)
private theorem interval215104 : Range fixed 215104 128 := verified_hot (by decide +kernel)
private theorem interval215232 : Range fixed 215232 128 := verified_hot (by decide +kernel)

theorem page207 : Range fixed 214336 1024 :=
  (((interval214336.append interval214464).append (interval214592.append interval214720)).append ((interval214848.append interval214976).append (interval215104.append interval215232)))

end Sic4.Anchor.Replay.GraphTrace
