import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 238913 through 239936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval238912 : Range fixed 238912 128 := verified_hot (by decide +kernel)
private theorem interval239040 : Range fixed 239040 128 := verified_hot (by decide +kernel)
private theorem interval239168 : Range fixed 239168 128 := verified_hot (by decide +kernel)
private theorem interval239296 : Range fixed 239296 128 := verified_hot (by decide +kernel)
private theorem interval239424 : Range fixed 239424 128 := verified_hot (by decide +kernel)
private theorem interval239552 : Range fixed 239552 128 := verified_hot (by decide +kernel)
private theorem interval239680 : Range fixed 239680 128 := verified_hot (by decide +kernel)
private theorem interval239808 : Range fixed 239808 128 := verified_hot (by decide +kernel)

theorem page231 : Range fixed 238912 1024 :=
  (((interval238912.append interval239040).append (interval239168.append interval239296)).append ((interval239424.append interval239552).append (interval239680.append interval239808)))

end Sic4.Anchor.Replay.GraphTrace
