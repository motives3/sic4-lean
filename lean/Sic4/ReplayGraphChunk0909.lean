import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 933185 through 934208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval933184 : Range fixed 933184 128 := verified_hot (by decide +kernel)
private theorem interval933312 : Range fixed 933312 128 := verified_hot (by decide +kernel)
private theorem interval933440 : Range fixed 933440 128 := verified_hot (by decide +kernel)
private theorem interval933568 : Range fixed 933568 128 := verified_hot (by decide +kernel)
private theorem interval933696 : Range fixed 933696 128 := verified_hot (by decide +kernel)
private theorem interval933824 : Range fixed 933824 128 := verified_hot (by decide +kernel)
private theorem interval933952 : Range fixed 933952 128 := verified_hot (by decide +kernel)
private theorem interval934080 : Range fixed 934080 128 := verified_hot (by decide +kernel)

theorem page909 : Range fixed 933184 1024 :=
  (((interval933184.append interval933312).append (interval933440.append interval933568)).append ((interval933696.append interval933824).append (interval933952.append interval934080)))

end Sic4.Anchor.Replay.GraphTrace
