import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 549185 through 550208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval549184 : Range fixed 549184 128 := verified_hot (by decide +kernel)
private theorem interval549312 : Range fixed 549312 128 := verified_hot (by decide +kernel)
private theorem interval549440 : Range fixed 549440 128 := verified_hot (by decide +kernel)
private theorem interval549568 : Range fixed 549568 128 := verified_hot (by decide +kernel)
private theorem interval549696 : Range fixed 549696 128 := verified_hot (by decide +kernel)
private theorem interval549824 : Range fixed 549824 128 := verified_hot (by decide +kernel)
private theorem interval549952 : Range fixed 549952 128 := verified_hot (by decide +kernel)
private theorem interval550080 : Range fixed 550080 128 := verified_hot (by decide +kernel)

theorem page534 : Range fixed 549184 1024 :=
  (((interval549184.append interval549312).append (interval549440.append interval549568)).append ((interval549696.append interval549824).append (interval549952.append interval550080)))

end Sic4.Anchor.Replay.GraphTrace
