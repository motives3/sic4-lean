import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 485697 through 486720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval485696 : Range fixed 485696 128 := verified_hot (by decide +kernel)
private theorem interval485824 : Range fixed 485824 128 := verified_hot (by decide +kernel)
private theorem interval485952 : Range fixed 485952 128 := verified_hot (by decide +kernel)
private theorem interval486080 : Range fixed 486080 128 := verified_hot (by decide +kernel)
private theorem interval486208 : Range fixed 486208 128 := verified_hot (by decide +kernel)
private theorem interval486336 : Range fixed 486336 128 := verified_hot (by decide +kernel)
private theorem interval486464 : Range fixed 486464 128 := verified_hot (by decide +kernel)
private theorem interval486592 : Range fixed 486592 128 := verified_hot (by decide +kernel)

theorem page472 : Range fixed 485696 1024 :=
  (((interval485696.append interval485824).append (interval485952.append interval486080)).append ((interval486208.append interval486336).append (interval486464.append interval486592)))

end Sic4.Anchor.Replay.GraphTrace
