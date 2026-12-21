import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 917825 through 918848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval917824 : Range fixed 917824 128 := verified_hot (by decide +kernel)
private theorem interval917952 : Range fixed 917952 128 := verified_hot (by decide +kernel)
private theorem interval918080 : Range fixed 918080 128 := verified_hot (by decide +kernel)
private theorem interval918208 : Range fixed 918208 128 := verified_hot (by decide +kernel)
private theorem interval918336 : Range fixed 918336 128 := verified_hot (by decide +kernel)
private theorem interval918464 : Range fixed 918464 128 := verified_hot (by decide +kernel)
private theorem interval918592 : Range fixed 918592 128 := verified_hot (by decide +kernel)
private theorem interval918720 : Range fixed 918720 128 := verified_hot (by decide +kernel)

theorem page894 : Range fixed 917824 1024 :=
  (((interval917824.append interval917952).append (interval918080.append interval918208)).append ((interval918336.append interval918464).append (interval918592.append interval918720)))

end Sic4.Anchor.Replay.GraphTrace
