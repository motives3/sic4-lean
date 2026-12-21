import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 440641 through 441664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval440640 : Range fixed 440640 128 := verified_hot (by decide +kernel)
private theorem interval440768 : Range fixed 440768 128 := verified_hot (by decide +kernel)
private theorem interval440896 : Range fixed 440896 128 := verified_hot (by decide +kernel)
private theorem interval441024 : Range fixed 441024 128 := verified_hot (by decide +kernel)
private theorem interval441152 : Range fixed 441152 128 := verified_hot (by decide +kernel)
private theorem interval441280 : Range fixed 441280 128 := verified_hot (by decide +kernel)
private theorem interval441408 : Range fixed 441408 128 := verified_hot (by decide +kernel)
private theorem interval441536 : Range fixed 441536 128 := verified_hot (by decide +kernel)

theorem page428 : Range fixed 440640 1024 :=
  (((interval440640.append interval440768).append (interval440896.append interval441024)).append ((interval441152.append interval441280).append (interval441408.append interval441536)))

end Sic4.Anchor.Replay.GraphTrace
