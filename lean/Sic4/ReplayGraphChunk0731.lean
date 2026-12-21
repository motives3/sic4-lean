import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 750913 through 751936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval750912 : Range fixed 750912 128 := verified_hot (by decide +kernel)
private theorem interval751040 : Range fixed 751040 128 := verified_hot (by decide +kernel)
private theorem interval751168 : Range fixed 751168 128 := verified_hot (by decide +kernel)
private theorem interval751296 : Range fixed 751296 128 := verified_hot (by decide +kernel)
private theorem interval751424 : Range fixed 751424 128 := verified_hot (by decide +kernel)
private theorem interval751552 : Range fixed 751552 128 := verified_hot (by decide +kernel)
private theorem interval751680 : Range fixed 751680 128 := verified_hot (by decide +kernel)
private theorem interval751808 : Range fixed 751808 128 := verified_hot (by decide +kernel)

theorem page731 : Range fixed 750912 1024 :=
  (((interval750912.append interval751040).append (interval751168.append interval751296)).append ((interval751424.append interval751552).append (interval751680.append interval751808)))

end Sic4.Anchor.Replay.GraphTrace
