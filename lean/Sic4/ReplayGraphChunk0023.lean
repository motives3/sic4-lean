import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 25921 through 26944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval25920 : Range fixed 25920 128 := verified_hot (by decide +kernel)
private theorem interval26048 : Range fixed 26048 128 := verified_hot (by decide +kernel)
private theorem interval26176 : Range fixed 26176 128 := verified_hot (by decide +kernel)
private theorem interval26304 : Range fixed 26304 128 := verified_hot (by decide +kernel)
private theorem interval26432 : Range fixed 26432 128 := verified_hot (by decide +kernel)
private theorem interval26560 : Range fixed 26560 128 := verified_hot (by decide +kernel)
private theorem interval26688 : Range fixed 26688 128 := verified_hot (by decide +kernel)
private theorem interval26816 : Range fixed 26816 128 := verified_hot (by decide +kernel)

theorem page23 : Range fixed 25920 1024 :=
  (((interval25920.append interval26048).append (interval26176.append interval26304)).append ((interval26432.append interval26560).append (interval26688.append interval26816)))

end Sic4.Anchor.Replay.GraphTrace
