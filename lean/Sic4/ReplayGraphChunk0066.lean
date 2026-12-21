import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 69953 through 70976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval69952 : Range fixed 69952 128 := verified_hot (by decide +kernel)
private theorem interval70080 : Range fixed 70080 128 := verified_hot (by decide +kernel)
private theorem interval70208 : Range fixed 70208 128 := verified_hot (by decide +kernel)
private theorem interval70336 : Range fixed 70336 128 := verified_hot (by decide +kernel)
private theorem interval70464 : Range fixed 70464 128 := verified_hot (by decide +kernel)
private theorem interval70592 : Range fixed 70592 128 := verified_hot (by decide +kernel)
private theorem interval70720 : Range fixed 70720 128 := verified_hot (by decide +kernel)
private theorem interval70848 : Range fixed 70848 128 := verified_hot (by decide +kernel)

theorem page66 : Range fixed 69952 1024 :=
  (((interval69952.append interval70080).append (interval70208.append interval70336)).append ((interval70464.append interval70592).append (interval70720.append interval70848)))

end Sic4.Anchor.Replay.GraphTrace
