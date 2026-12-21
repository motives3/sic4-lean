import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 805185 through 806208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval805184 : Range fixed 805184 128 := verified_hot (by decide +kernel)
private theorem interval805312 : Range fixed 805312 128 := verified_hot (by decide +kernel)
private theorem interval805440 : Range fixed 805440 128 := verified_hot (by decide +kernel)
private theorem interval805568 : Range fixed 805568 128 := verified_hot (by decide +kernel)
private theorem interval805696 : Range fixed 805696 128 := verified_hot (by decide +kernel)
private theorem interval805824 : Range fixed 805824 128 := verified_hot (by decide +kernel)
private theorem interval805952 : Range fixed 805952 128 := verified_hot (by decide +kernel)
private theorem interval806080 : Range fixed 806080 128 := verified_hot (by decide +kernel)

theorem page784 : Range fixed 805184 1024 :=
  (((interval805184.append interval805312).append (interval805440.append interval805568)).append ((interval805696.append interval805824).append (interval805952.append interval806080)))

end Sic4.Anchor.Replay.GraphTrace
