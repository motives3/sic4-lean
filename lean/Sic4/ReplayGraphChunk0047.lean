import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 50497 through 51520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval50496 : Range fixed 50496 128 := verified_hot (by decide +kernel)
private theorem interval50624 : Range fixed 50624 128 := verified_hot (by decide +kernel)
private theorem interval50752 : Range fixed 50752 128 := verified_hot (by decide +kernel)
private theorem interval50880 : Range fixed 50880 128 := verified_hot (by decide +kernel)
private theorem interval51008 : Range fixed 51008 128 := verified_hot (by decide +kernel)
private theorem interval51136 : Range fixed 51136 128 := verified_hot (by decide +kernel)
private theorem interval51264 : Range fixed 51264 128 := verified_hot (by decide +kernel)
private theorem interval51392 : Range fixed 51392 128 := verified_hot (by decide +kernel)

theorem page47 : Range fixed 50496 1024 :=
  (((interval50496.append interval50624).append (interval50752.append interval50880)).append ((interval51008.append interval51136).append (interval51264.append interval51392)))

end Sic4.Anchor.Replay.GraphTrace
