import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 239937 through 240960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval239936 : Range fixed 239936 128 := verified_hot (by decide +kernel)
private theorem interval240064 : Range fixed 240064 128 := verified_hot (by decide +kernel)
private theorem interval240192 : Range fixed 240192 128 := verified_hot (by decide +kernel)
private theorem interval240320 : Range fixed 240320 128 := verified_hot (by decide +kernel)
private theorem interval240448 : Range fixed 240448 128 := verified_hot (by decide +kernel)
private theorem interval240576 : Range fixed 240576 128 := verified_hot (by decide +kernel)
private theorem interval240704 : Range fixed 240704 128 := verified_hot (by decide +kernel)
private theorem interval240832 : Range fixed 240832 128 := verified_hot (by decide +kernel)

theorem page232 : Range fixed 239936 1024 :=
  (((interval239936.append interval240064).append (interval240192.append interval240320)).append ((interval240448.append interval240576).append (interval240704.append interval240832)))

end Sic4.Anchor.Replay.GraphTrace
