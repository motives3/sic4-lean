import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 742721 through 743744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval742720 : Range fixed 742720 128 := verified_hot (by decide +kernel)
private theorem interval742848 : Range fixed 742848 128 := verified_hot (by decide +kernel)
private theorem interval742976 : Range fixed 742976 128 := verified_hot (by decide +kernel)
private theorem interval743104 : Range fixed 743104 128 := verified_hot (by decide +kernel)
private theorem interval743232 : Range fixed 743232 128 := verified_hot (by decide +kernel)
private theorem interval743360 : Range fixed 743360 128 := verified_hot (by decide +kernel)
private theorem interval743488 : Range fixed 743488 128 := verified_hot (by decide +kernel)
private theorem interval743616 : Range fixed 743616 128 := verified_hot (by decide +kernel)

theorem page723 : Range fixed 742720 1024 :=
  (((interval742720.append interval742848).append (interval742976.append interval743104)).append ((interval743232.append interval743360).append (interval743488.append interval743616)))

end Sic4.Anchor.Replay.GraphTrace
