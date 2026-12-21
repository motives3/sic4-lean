import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 113985 through 115008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval113984 : Range fixed 113984 128 := verified_hot (by decide +kernel)
private theorem interval114112 : Range fixed 114112 128 := verified_hot (by decide +kernel)
private theorem interval114240 : Range fixed 114240 128 := verified_hot (by decide +kernel)
private theorem interval114368 : Range fixed 114368 128 := verified_hot (by decide +kernel)
private theorem interval114496 : Range fixed 114496 128 := verified_hot (by decide +kernel)
private theorem interval114624 : Range fixed 114624 128 := verified_hot (by decide +kernel)
private theorem interval114752 : Range fixed 114752 128 := verified_hot (by decide +kernel)
private theorem interval114880 : Range fixed 114880 128 := verified_hot (by decide +kernel)

theorem page109 : Range fixed 113984 1024 :=
  (((interval113984.append interval114112).append (interval114240.append interval114368)).append ((interval114496.append interval114624).append (interval114752.append interval114880)))

end Sic4.Anchor.Replay.GraphTrace
