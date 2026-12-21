import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 613697 through 614720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval613696 : Range fixed 613696 128 := verified_hot (by decide +kernel)
private theorem interval613824 : Range fixed 613824 128 := verified_hot (by decide +kernel)
private theorem interval613952 : Range fixed 613952 128 := verified_hot (by decide +kernel)
private theorem interval614080 : Range fixed 614080 128 := verified_hot (by decide +kernel)
private theorem interval614208 : Range fixed 614208 128 := verified_hot (by decide +kernel)
private theorem interval614336 : Range fixed 614336 128 := verified_hot (by decide +kernel)
private theorem interval614464 : Range fixed 614464 128 := verified_hot (by decide +kernel)
private theorem interval614592 : Range fixed 614592 128 := verified_hot (by decide +kernel)

theorem page597 : Range fixed 613696 1024 :=
  (((interval613696.append interval613824).append (interval613952.append interval614080)).append ((interval614208.append interval614336).append (interval614464.append interval614592)))

end Sic4.Anchor.Replay.GraphTrace
