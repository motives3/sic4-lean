import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 394561 through 395584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval394560 : Range fixed 394560 128 := verified_hot (by decide +kernel)
private theorem interval394688 : Range fixed 394688 128 := verified_hot (by decide +kernel)
private theorem interval394816 : Range fixed 394816 128 := verified_hot (by decide +kernel)
private theorem interval394944 : Range fixed 394944 128 := verified_hot (by decide +kernel)
private theorem interval395072 : Range fixed 395072 128 := verified_hot (by decide +kernel)
private theorem interval395200 : Range fixed 395200 128 := verified_hot (by decide +kernel)
private theorem interval395328 : Range fixed 395328 128 := verified_hot (by decide +kernel)
private theorem interval395456 : Range fixed 395456 128 := verified_hot (by decide +kernel)

theorem page383 : Range fixed 394560 1024 :=
  (((interval394560.append interval394688).append (interval394816.append interval394944)).append ((interval395072.append interval395200).append (interval395328.append interval395456)))

end Sic4.Anchor.Replay.GraphTrace
