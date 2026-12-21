import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 230721 through 231744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval230720 : Range fixed 230720 128 := verified_hot (by decide +kernel)
private theorem interval230848 : Range fixed 230848 128 := verified_hot (by decide +kernel)
private theorem interval230976 : Range fixed 230976 128 := verified_hot (by decide +kernel)
private theorem interval231104 : Range fixed 231104 128 := verified_hot (by decide +kernel)
private theorem interval231232 : Range fixed 231232 128 := verified_hot (by decide +kernel)
private theorem interval231360 : Range fixed 231360 128 := verified_hot (by decide +kernel)
private theorem interval231488 : Range fixed 231488 128 := verified_hot (by decide +kernel)
private theorem interval231616 : Range fixed 231616 128 := verified_hot (by decide +kernel)

theorem page223 : Range fixed 230720 1024 :=
  (((interval230720.append interval230848).append (interval230976.append interval231104)).append ((interval231232.append interval231360).append (interval231488.append interval231616)))

end Sic4.Anchor.Replay.GraphTrace
