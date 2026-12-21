import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1079617 through 1080640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1079616 : Range fixed 1079616 128 := verified_hot (by decide +kernel)
private theorem interval1079744 : Range fixed 1079744 128 := verified_hot (by decide +kernel)
private theorem interval1079872 : Range fixed 1079872 128 := verified_hot (by decide +kernel)
private theorem interval1080000 : Range fixed 1080000 128 := verified_hot (by decide +kernel)
private theorem interval1080128 : Range fixed 1080128 128 := verified_hot (by decide +kernel)
private theorem interval1080256 : Range fixed 1080256 128 := verified_hot (by decide +kernel)
private theorem interval1080384 : Range fixed 1080384 128 := verified_hot (by decide +kernel)
private theorem interval1080512 : Range fixed 1080512 128 := verified_hot (by decide +kernel)

theorem page1052 : Range fixed 1079616 1024 :=
  (((interval1079616.append interval1079744).append (interval1079872.append interval1080000)).append ((interval1080128.append interval1080256).append (interval1080384.append interval1080512)))

end Sic4.Anchor.Replay.GraphTrace
