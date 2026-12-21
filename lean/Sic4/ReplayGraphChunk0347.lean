import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 357697 through 358720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval357696 : Range fixed 357696 128 := verified_hot (by decide +kernel)
private theorem interval357824 : Range fixed 357824 128 := verified_hot (by decide +kernel)
private theorem interval357952 : Range fixed 357952 128 := verified_hot (by decide +kernel)
private theorem interval358080 : Range fixed 358080 128 := verified_hot (by decide +kernel)
private theorem interval358208 : Range fixed 358208 128 := verified_hot (by decide +kernel)
private theorem interval358336 : Range fixed 358336 128 := verified_hot (by decide +kernel)
private theorem interval358464 : Range fixed 358464 128 := verified_hot (by decide +kernel)
private theorem interval358592 : Range fixed 358592 128 := verified_hot (by decide +kernel)

theorem page347 : Range fixed 357696 1024 :=
  (((interval357696.append interval357824).append (interval357952.append interval358080)).append ((interval358208.append interval358336).append (interval358464.append interval358592)))

end Sic4.Anchor.Replay.GraphTrace
