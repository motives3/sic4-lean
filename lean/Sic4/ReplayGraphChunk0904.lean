import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 928065 through 929088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval928064 : Range fixed 928064 128 := verified_hot (by decide +kernel)
private theorem interval928192 : Range fixed 928192 128 := verified_hot (by decide +kernel)
private theorem interval928320 : Range fixed 928320 128 := verified_hot (by decide +kernel)
private theorem interval928448 : Range fixed 928448 128 := verified_hot (by decide +kernel)
private theorem interval928576 : Range fixed 928576 128 := verified_hot (by decide +kernel)
private theorem interval928704 : Range fixed 928704 128 := verified_hot (by decide +kernel)
private theorem interval928832 : Range fixed 928832 128 := verified_hot (by decide +kernel)
private theorem interval928960 : Range fixed 928960 128 := verified_hot (by decide +kernel)

theorem page904 : Range fixed 928064 1024 :=
  (((interval928064.append interval928192).append (interval928320.append interval928448)).append ((interval928576.append interval928704).append (interval928832.append interval928960)))

end Sic4.Anchor.Replay.GraphTrace
