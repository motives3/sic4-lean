import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 979265 through 980288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval979264 : Range fixed 979264 128 := verified_hot (by decide +kernel)
private theorem interval979392 : Range fixed 979392 128 := verified_hot (by decide +kernel)
private theorem interval979520 : Range fixed 979520 128 := verified_hot (by decide +kernel)
private theorem interval979648 : Range fixed 979648 128 := verified_hot (by decide +kernel)
private theorem interval979776 : Range fixed 979776 128 := verified_hot (by decide +kernel)
private theorem interval979904 : Range fixed 979904 128 := verified_hot (by decide +kernel)
private theorem interval980032 : Range fixed 980032 128 := verified_hot (by decide +kernel)
private theorem interval980160 : Range fixed 980160 128 := verified_hot (by decide +kernel)

theorem page954 : Range fixed 979264 1024 :=
  (((interval979264.append interval979392).append (interval979520.append interval979648)).append ((interval979776.append interval979904).append (interval980032.append interval980160)))

end Sic4.Anchor.Replay.GraphTrace
