import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 339265 through 340288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval339264 : Range fixed 339264 128 := verified_hot (by decide +kernel)
private theorem interval339392 : Range fixed 339392 128 := verified_hot (by decide +kernel)
private theorem interval339520 : Range fixed 339520 128 := verified_hot (by decide +kernel)
private theorem interval339648 : Range fixed 339648 128 := verified_hot (by decide +kernel)
private theorem interval339776 : Range fixed 339776 128 := verified_hot (by decide +kernel)
private theorem interval339904 : Range fixed 339904 128 := verified_hot (by decide +kernel)
private theorem interval340032 : Range fixed 340032 128 := verified_hot (by decide +kernel)
private theorem interval340160 : Range fixed 340160 128 := verified_hot (by decide +kernel)

theorem page329 : Range fixed 339264 1024 :=
  (((interval339264.append interval339392).append (interval339520.append interval339648)).append ((interval339776.append interval339904).append (interval340032.append interval340160)))

end Sic4.Anchor.Replay.GraphTrace
