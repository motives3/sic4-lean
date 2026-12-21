import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 746817 through 747840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval746816 : Range fixed 746816 128 := verified_hot (by decide +kernel)
private theorem interval746944 : Range fixed 746944 128 := verified_hot (by decide +kernel)
private theorem interval747072 : Range fixed 747072 128 := verified_hot (by decide +kernel)
private theorem interval747200 : Range fixed 747200 128 := verified_hot (by decide +kernel)
private theorem interval747328 : Range fixed 747328 128 := verified_hot (by decide +kernel)
private theorem interval747456 : Range fixed 747456 128 := verified_hot (by decide +kernel)
private theorem interval747584 : Range fixed 747584 128 := verified_hot (by decide +kernel)
private theorem interval747712 : Range fixed 747712 128 := verified_hot (by decide +kernel)

theorem page727 : Range fixed 746816 1024 :=
  (((interval746816.append interval746944).append (interval747072.append interval747200)).append ((interval747328.append interval747456).append (interval747584.append interval747712)))

end Sic4.Anchor.Replay.GraphTrace
