import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 731457 through 732480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval731456 : Range fixed 731456 128 := verified_hot (by decide +kernel)
private theorem interval731584 : Range fixed 731584 128 := verified_hot (by decide +kernel)
private theorem interval731712 : Range fixed 731712 128 := verified_hot (by decide +kernel)
private theorem interval731840 : Range fixed 731840 128 := verified_hot (by decide +kernel)
private theorem interval731968 : Range fixed 731968 128 := verified_hot (by decide +kernel)
private theorem interval732096 : Range fixed 732096 128 := verified_hot (by decide +kernel)
private theorem interval732224 : Range fixed 732224 128 := verified_hot (by decide +kernel)
private theorem interval732352 : Range fixed 732352 128 := verified_hot (by decide +kernel)

theorem page712 : Range fixed 731456 1024 :=
  (((interval731456.append interval731584).append (interval731712.append interval731840)).append ((interval731968.append interval732096).append (interval732224.append interval732352)))

end Sic4.Anchor.Replay.GraphTrace
