import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 189761 through 190784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval189760 : Range fixed 189760 128 := verified_hot (by decide +kernel)
private theorem interval189888 : Range fixed 189888 128 := verified_hot (by decide +kernel)
private theorem interval190016 : Range fixed 190016 128 := verified_hot (by decide +kernel)
private theorem interval190144 : Range fixed 190144 128 := verified_hot (by decide +kernel)
private theorem interval190272 : Range fixed 190272 128 := verified_hot (by decide +kernel)
private theorem interval190400 : Range fixed 190400 128 := verified_hot (by decide +kernel)
private theorem interval190528 : Range fixed 190528 128 := verified_hot (by decide +kernel)
private theorem interval190656 : Range fixed 190656 128 := verified_hot (by decide +kernel)

theorem page183 : Range fixed 189760 1024 :=
  (((interval189760.append interval189888).append (interval190016.append interval190144)).append ((interval190272.append interval190400).append (interval190528.append interval190656)))

end Sic4.Anchor.Replay.GraphTrace
