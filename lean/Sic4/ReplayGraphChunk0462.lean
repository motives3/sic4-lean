import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 475457 through 476480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval475456 : Range fixed 475456 128 := verified_hot (by decide +kernel)
private theorem interval475584 : Range fixed 475584 128 := verified_hot (by decide +kernel)
private theorem interval475712 : Range fixed 475712 128 := verified_hot (by decide +kernel)
private theorem interval475840 : Range fixed 475840 128 := verified_hot (by decide +kernel)
private theorem interval475968 : Range fixed 475968 128 := verified_hot (by decide +kernel)
private theorem interval476096 : Range fixed 476096 128 := verified_hot (by decide +kernel)
private theorem interval476224 : Range fixed 476224 128 := verified_hot (by decide +kernel)
private theorem interval476352 : Range fixed 476352 128 := verified_hot (by decide +kernel)

theorem page462 : Range fixed 475456 1024 :=
  (((interval475456.append interval475584).append (interval475712.append interval475840)).append ((interval475968.append interval476096).append (interval476224.append interval476352)))

end Sic4.Anchor.Replay.GraphTrace
