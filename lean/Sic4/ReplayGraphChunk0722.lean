import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 741697 through 742720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval741696 : Range fixed 741696 128 := verified_hot (by decide +kernel)
private theorem interval741824 : Range fixed 741824 128 := verified_hot (by decide +kernel)
private theorem interval741952 : Range fixed 741952 128 := verified_hot (by decide +kernel)
private theorem interval742080 : Range fixed 742080 128 := verified_hot (by decide +kernel)
private theorem interval742208 : Range fixed 742208 128 := verified_hot (by decide +kernel)
private theorem interval742336 : Range fixed 742336 128 := verified_hot (by decide +kernel)
private theorem interval742464 : Range fixed 742464 128 := verified_hot (by decide +kernel)
private theorem interval742592 : Range fixed 742592 128 := verified_hot (by decide +kernel)

theorem page722 : Range fixed 741696 1024 :=
  (((interval741696.append interval741824).append (interval741952.append interval742080)).append ((interval742208.append interval742336).append (interval742464.append interval742592)))

end Sic4.Anchor.Replay.GraphTrace
