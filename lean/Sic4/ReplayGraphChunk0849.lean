import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 871745 through 872768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval871744 : Range fixed 871744 128 := verified_hot (by decide +kernel)
private theorem interval871872 : Range fixed 871872 128 := verified_hot (by decide +kernel)
private theorem interval872000 : Range fixed 872000 128 := verified_hot (by decide +kernel)
private theorem interval872128 : Range fixed 872128 128 := verified_hot (by decide +kernel)
private theorem interval872256 : Range fixed 872256 128 := verified_hot (by decide +kernel)
private theorem interval872384 : Range fixed 872384 128 := verified_hot (by decide +kernel)
private theorem interval872512 : Range fixed 872512 128 := verified_hot (by decide +kernel)
private theorem interval872640 : Range fixed 872640 128 := verified_hot (by decide +kernel)

theorem page849 : Range fixed 871744 1024 :=
  (((interval871744.append interval871872).append (interval872000.append interval872128)).append ((interval872256.append interval872384).append (interval872512.append interval872640)))

end Sic4.Anchor.Replay.GraphTrace
