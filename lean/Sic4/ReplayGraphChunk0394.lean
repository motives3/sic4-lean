import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 405825 through 406848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval405824 : Range fixed 405824 128 := verified_hot (by decide +kernel)
private theorem interval405952 : Range fixed 405952 128 := verified_hot (by decide +kernel)
private theorem interval406080 : Range fixed 406080 128 := verified_hot (by decide +kernel)
private theorem interval406208 : Range fixed 406208 128 := verified_hot (by decide +kernel)
private theorem interval406336 : Range fixed 406336 128 := verified_hot (by decide +kernel)
private theorem interval406464 : Range fixed 406464 128 := verified_hot (by decide +kernel)
private theorem interval406592 : Range fixed 406592 128 := verified_hot (by decide +kernel)
private theorem interval406720 : Range fixed 406720 128 := verified_hot (by decide +kernel)

theorem page394 : Range fixed 405824 1024 :=
  (((interval405824.append interval405952).append (interval406080.append interval406208)).append ((interval406336.append interval406464).append (interval406592.append interval406720)))

end Sic4.Anchor.Replay.GraphTrace
