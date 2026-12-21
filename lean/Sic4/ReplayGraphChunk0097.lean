import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 101697 through 102720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval101696 : Range fixed 101696 128 := verified_hot (by decide +kernel)
private theorem interval101824 : Range fixed 101824 128 := verified_hot (by decide +kernel)
private theorem interval101952 : Range fixed 101952 128 := verified_hot (by decide +kernel)
private theorem interval102080 : Range fixed 102080 128 := verified_hot (by decide +kernel)
private theorem interval102208 : Range fixed 102208 128 := verified_hot (by decide +kernel)
private theorem interval102336 : Range fixed 102336 128 := verified_hot (by decide +kernel)
private theorem interval102464 : Range fixed 102464 128 := verified_hot (by decide +kernel)
private theorem interval102592 : Range fixed 102592 128 := verified_hot (by decide +kernel)

theorem page97 : Range fixed 101696 1024 :=
  (((interval101696.append interval101824).append (interval101952.append interval102080)).append ((interval102208.append interval102336).append (interval102464.append interval102592)))

end Sic4.Anchor.Replay.GraphTrace
