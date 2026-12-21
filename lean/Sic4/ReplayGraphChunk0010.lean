import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 12609 through 13632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval12608 : Range fixed 12608 128 := verified_hot (by decide +kernel)
private theorem interval12736 : Range fixed 12736 128 := verified_hot (by decide +kernel)
private theorem interval12864 : Range fixed 12864 128 := verified_hot (by decide +kernel)
private theorem interval12992 : Range fixed 12992 128 := verified_hot (by decide +kernel)
private theorem interval13120 : Range fixed 13120 128 := verified_hot (by decide +kernel)
private theorem interval13248 : Range fixed 13248 128 := verified_hot (by decide +kernel)
private theorem interval13376 : Range fixed 13376 128 := verified_hot (by decide +kernel)
private theorem interval13504 : Range fixed 13504 128 := verified_hot (by decide +kernel)

theorem page10 : Range fixed 12608 1024 :=
  (((interval12608.append interval12736).append (interval12864.append interval12992)).append ((interval13120.append interval13248).append (interval13376.append interval13504)))

end Sic4.Anchor.Replay.GraphTrace
