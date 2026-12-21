import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 406849 through 407872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval406848 : Range fixed 406848 128 := verified_hot (by decide +kernel)
private theorem interval406976 : Range fixed 406976 128 := verified_hot (by decide +kernel)
private theorem interval407104 : Range fixed 407104 128 := verified_hot (by decide +kernel)
private theorem interval407232 : Range fixed 407232 128 := verified_hot (by decide +kernel)
private theorem interval407360 : Range fixed 407360 128 := verified_hot (by decide +kernel)
private theorem interval407488 : Range fixed 407488 128 := verified_hot (by decide +kernel)
private theorem interval407616 : Range fixed 407616 128 := verified_hot (by decide +kernel)
private theorem interval407744 : Range fixed 407744 128 := verified_hot (by decide +kernel)

theorem page395 : Range fixed 406848 1024 :=
  (((interval406848.append interval406976).append (interval407104.append interval407232)).append ((interval407360.append interval407488).append (interval407616.append interval407744)))

end Sic4.Anchor.Replay.GraphTrace
