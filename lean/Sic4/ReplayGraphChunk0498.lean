import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 512321 through 513344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval512320 : Range fixed 512320 128 := verified_hot (by decide +kernel)
private theorem interval512448 : Range fixed 512448 128 := verified_hot (by decide +kernel)
private theorem interval512576 : Range fixed 512576 128 := verified_hot (by decide +kernel)
private theorem interval512704 : Range fixed 512704 128 := verified_hot (by decide +kernel)
private theorem interval512832 : Range fixed 512832 128 := verified_hot (by decide +kernel)
private theorem interval512960 : Range fixed 512960 128 := verified_hot (by decide +kernel)
private theorem interval513088 : Range fixed 513088 128 := verified_hot (by decide +kernel)
private theorem interval513216 : Range fixed 513216 128 := verified_hot (by decide +kernel)

theorem page498 : Range fixed 512320 1024 :=
  (((interval512320.append interval512448).append (interval512576.append interval512704)).append ((interval512832.append interval512960).append (interval513088.append interval513216)))

end Sic4.Anchor.Replay.GraphTrace
