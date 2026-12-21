import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 623937 through 624960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval623936 : Range fixed 623936 128 := verified_hot (by decide +kernel)
private theorem interval624064 : Range fixed 624064 128 := verified_hot (by decide +kernel)
private theorem interval624192 : Range fixed 624192 128 := verified_hot (by decide +kernel)
private theorem interval624320 : Range fixed 624320 128 := verified_hot (by decide +kernel)
private theorem interval624448 : Range fixed 624448 128 := verified_hot (by decide +kernel)
private theorem interval624576 : Range fixed 624576 128 := verified_hot (by decide +kernel)
private theorem interval624704 : Range fixed 624704 128 := verified_hot (by decide +kernel)
private theorem interval624832 : Range fixed 624832 128 := verified_hot (by decide +kernel)

theorem page607 : Range fixed 623936 1024 :=
  (((interval623936.append interval624064).append (interval624192.append interval624320)).append ((interval624448.append interval624576).append (interval624704.append interval624832)))

end Sic4.Anchor.Replay.GraphTrace
