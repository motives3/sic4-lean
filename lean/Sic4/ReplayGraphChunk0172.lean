import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 178497 through 179520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval178496 : Range fixed 178496 128 := verified_hot (by decide +kernel)
private theorem interval178624 : Range fixed 178624 128 := verified_hot (by decide +kernel)
private theorem interval178752 : Range fixed 178752 128 := verified_hot (by decide +kernel)
private theorem interval178880 : Range fixed 178880 128 := verified_hot (by decide +kernel)
private theorem interval179008 : Range fixed 179008 128 := verified_hot (by decide +kernel)
private theorem interval179136 : Range fixed 179136 128 := verified_hot (by decide +kernel)
private theorem interval179264 : Range fixed 179264 128 := verified_hot (by decide +kernel)
private theorem interval179392 : Range fixed 179392 128 := verified_hot (by decide +kernel)

theorem page172 : Range fixed 178496 1024 :=
  (((interval178496.append interval178624).append (interval178752.append interval178880)).append ((interval179008.append interval179136).append (interval179264.append interval179392)))

end Sic4.Anchor.Replay.GraphTrace
