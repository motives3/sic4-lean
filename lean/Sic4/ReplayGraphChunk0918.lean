import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 942401 through 943424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval942400 : Range fixed 942400 128 := verified_hot (by decide +kernel)
private theorem interval942528 : Range fixed 942528 128 := verified_hot (by decide +kernel)
private theorem interval942656 : Range fixed 942656 128 := verified_hot (by decide +kernel)
private theorem interval942784 : Range fixed 942784 128 := verified_hot (by decide +kernel)
private theorem interval942912 : Range fixed 942912 128 := verified_hot (by decide +kernel)
private theorem interval943040 : Range fixed 943040 128 := verified_hot (by decide +kernel)
private theorem interval943168 : Range fixed 943168 128 := verified_hot (by decide +kernel)
private theorem interval943296 : Range fixed 943296 128 := verified_hot (by decide +kernel)

theorem page918 : Range fixed 942400 1024 :=
  (((interval942400.append interval942528).append (interval942656.append interval942784)).append ((interval942912.append interval943040).append (interval943168.append interval943296)))

end Sic4.Anchor.Replay.GraphTrace
