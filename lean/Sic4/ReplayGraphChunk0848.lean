import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 870721 through 871744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval870720 : Range fixed 870720 128 := verified_hot (by decide +kernel)
private theorem interval870848 : Range fixed 870848 128 := verified_hot (by decide +kernel)
private theorem interval870976 : Range fixed 870976 128 := verified_hot (by decide +kernel)
private theorem interval871104 : Range fixed 871104 128 := verified_hot (by decide +kernel)
private theorem interval871232 : Range fixed 871232 128 := verified_hot (by decide +kernel)
private theorem interval871360 : Range fixed 871360 128 := verified_hot (by decide +kernel)
private theorem interval871488 : Range fixed 871488 128 := verified_hot (by decide +kernel)
private theorem interval871616 : Range fixed 871616 128 := verified_hot (by decide +kernel)

theorem page848 : Range fixed 870720 1024 :=
  (((interval870720.append interval870848).append (interval870976.append interval871104)).append ((interval871232.append interval871360).append (interval871488.append interval871616)))

end Sic4.Anchor.Replay.GraphTrace
