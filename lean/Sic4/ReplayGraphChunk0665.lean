import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 683329 through 684352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval683328 : Range fixed 683328 128 := verified_hot (by decide +kernel)
private theorem interval683456 : Range fixed 683456 128 := verified_hot (by decide +kernel)
private theorem interval683584 : Range fixed 683584 128 := verified_hot (by decide +kernel)
private theorem interval683712 : Range fixed 683712 128 := verified_hot (by decide +kernel)
private theorem interval683840 : Range fixed 683840 128 := verified_hot (by decide +kernel)
private theorem interval683968 : Range fixed 683968 128 := verified_hot (by decide +kernel)
private theorem interval684096 : Range fixed 684096 128 := verified_hot (by decide +kernel)
private theorem interval684224 : Range fixed 684224 128 := verified_hot (by decide +kernel)

theorem page665 : Range fixed 683328 1024 :=
  (((interval683328.append interval683456).append (interval683584.append interval683712)).append ((interval683840.append interval683968).append (interval684096.append interval684224)))

end Sic4.Anchor.Replay.GraphTrace
