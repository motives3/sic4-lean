import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 315713 through 316736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval315712 : Range fixed 315712 128 := verified_hot (by decide +kernel)
private theorem interval315840 : Range fixed 315840 128 := verified_hot (by decide +kernel)
private theorem interval315968 : Range fixed 315968 128 := verified_hot (by decide +kernel)
private theorem interval316096 : Range fixed 316096 128 := verified_hot (by decide +kernel)
private theorem interval316224 : Range fixed 316224 128 := verified_hot (by decide +kernel)
private theorem interval316352 : Range fixed 316352 128 := verified_hot (by decide +kernel)
private theorem interval316480 : Range fixed 316480 128 := verified_hot (by decide +kernel)
private theorem interval316608 : Range fixed 316608 128 := verified_hot (by decide +kernel)

theorem page306 : Range fixed 315712 1024 :=
  (((interval315712.append interval315840).append (interval315968.append interval316096)).append ((interval316224.append interval316352).append (interval316480.append interval316608)))

end Sic4.Anchor.Replay.GraphTrace
