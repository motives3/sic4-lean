import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 241985 through 243008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval241984 : Range fixed 241984 128 := verified_hot (by decide +kernel)
private theorem interval242112 : Range fixed 242112 128 := verified_hot (by decide +kernel)
private theorem interval242240 : Range fixed 242240 128 := verified_hot (by decide +kernel)
private theorem interval242368 : Range fixed 242368 128 := verified_hot (by decide +kernel)
private theorem interval242496 : Range fixed 242496 128 := verified_hot (by decide +kernel)
private theorem interval242624 : Range fixed 242624 128 := verified_hot (by decide +kernel)
private theorem interval242752 : Range fixed 242752 128 := verified_hot (by decide +kernel)
private theorem interval242880 : Range fixed 242880 128 := verified_hot (by decide +kernel)

theorem page234 : Range fixed 241984 1024 :=
  (((interval241984.append interval242112).append (interval242240.append interval242368)).append ((interval242496.append interval242624).append (interval242752.append interval242880)))

end Sic4.Anchor.Replay.GraphTrace
