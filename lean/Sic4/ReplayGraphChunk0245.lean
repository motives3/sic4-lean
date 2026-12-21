import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 253249 through 254272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval253248 : Range fixed 253248 128 := verified_hot (by decide +kernel)
private theorem interval253376 : Range fixed 253376 128 := verified_hot (by decide +kernel)
private theorem interval253504 : Range fixed 253504 128 := verified_hot (by decide +kernel)
private theorem interval253632 : Range fixed 253632 128 := verified_hot (by decide +kernel)
private theorem interval253760 : Range fixed 253760 128 := verified_hot (by decide +kernel)
private theorem interval253888 : Range fixed 253888 128 := verified_hot (by decide +kernel)
private theorem interval254016 : Range fixed 254016 128 := verified_hot (by decide +kernel)
private theorem interval254144 : Range fixed 254144 128 := verified_hot (by decide +kernel)

theorem page245 : Range fixed 253248 1024 :=
  (((interval253248.append interval253376).append (interval253504.append interval253632)).append ((interval253760.append interval253888).append (interval254016.append interval254144)))

end Sic4.Anchor.Replay.GraphTrace
