import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 177473 through 178496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval177472 : Range fixed 177472 128 := verified_hot (by decide +kernel)
private theorem interval177600 : Range fixed 177600 128 := verified_hot (by decide +kernel)
private theorem interval177728 : Range fixed 177728 128 := verified_hot (by decide +kernel)
private theorem interval177856 : Range fixed 177856 128 := verified_hot (by decide +kernel)
private theorem interval177984 : Range fixed 177984 128 := verified_hot (by decide +kernel)
private theorem interval178112 : Range fixed 178112 128 := verified_hot (by decide +kernel)
private theorem interval178240 : Range fixed 178240 128 := verified_hot (by decide +kernel)
private theorem interval178368 : Range fixed 178368 128 := verified_hot (by decide +kernel)

theorem page171 : Range fixed 177472 1024 :=
  (((interval177472.append interval177600).append (interval177728.append interval177856)).append ((interval177984.append interval178112).append (interval178240.append interval178368)))

end Sic4.Anchor.Replay.GraphTrace
