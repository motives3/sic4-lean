import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1007937 through 1008960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1007936 : Range fixed 1007936 128 := verified_hot (by decide +kernel)
private theorem interval1008064 : Range fixed 1008064 128 := verified_hot (by decide +kernel)
private theorem interval1008192 : Range fixed 1008192 128 := verified_hot (by decide +kernel)
private theorem interval1008320 : Range fixed 1008320 128 := verified_hot (by decide +kernel)
private theorem interval1008448 : Range fixed 1008448 128 := verified_hot (by decide +kernel)
private theorem interval1008576 : Range fixed 1008576 128 := verified_hot (by decide +kernel)
private theorem interval1008704 : Range fixed 1008704 128 := verified_hot (by decide +kernel)
private theorem interval1008832 : Range fixed 1008832 128 := verified_hot (by decide +kernel)

theorem page982 : Range fixed 1007936 1024 :=
  (((interval1007936.append interval1008064).append (interval1008192.append interval1008320)).append ((interval1008448.append interval1008576).append (interval1008704.append interval1008832)))

end Sic4.Anchor.Replay.GraphTrace
