import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 926017 through 927040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval926016 : Range fixed 926016 128 := verified_hot (by decide +kernel)
private theorem interval926144 : Range fixed 926144 128 := verified_hot (by decide +kernel)
private theorem interval926272 : Range fixed 926272 128 := verified_hot (by decide +kernel)
private theorem interval926400 : Range fixed 926400 128 := verified_hot (by decide +kernel)
private theorem interval926528 : Range fixed 926528 128 := verified_hot (by decide +kernel)
private theorem interval926656 : Range fixed 926656 128 := verified_hot (by decide +kernel)
private theorem interval926784 : Range fixed 926784 128 := verified_hot (by decide +kernel)
private theorem interval926912 : Range fixed 926912 128 := verified_hot (by decide +kernel)

theorem page902 : Range fixed 926016 1024 :=
  (((interval926016.append interval926144).append (interval926272.append interval926400)).append ((interval926528.append interval926656).append (interval926784.append interval926912)))

end Sic4.Anchor.Replay.GraphTrace
