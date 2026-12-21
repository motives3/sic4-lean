import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 846145 through 847168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval846144 : Range fixed 846144 128 := verified_hot (by decide +kernel)
private theorem interval846272 : Range fixed 846272 128 := verified_hot (by decide +kernel)
private theorem interval846400 : Range fixed 846400 128 := verified_hot (by decide +kernel)
private theorem interval846528 : Range fixed 846528 128 := verified_hot (by decide +kernel)
private theorem interval846656 : Range fixed 846656 128 := verified_hot (by decide +kernel)
private theorem interval846784 : Range fixed 846784 128 := verified_hot (by decide +kernel)
private theorem interval846912 : Range fixed 846912 128 := verified_hot (by decide +kernel)
private theorem interval847040 : Range fixed 847040 128 := verified_hot (by decide +kernel)

theorem page824 : Range fixed 846144 1024 :=
  (((interval846144.append interval846272).append (interval846400.append interval846528)).append ((interval846656.append interval846784).append (interval846912.append interval847040)))

end Sic4.Anchor.Replay.GraphTrace
