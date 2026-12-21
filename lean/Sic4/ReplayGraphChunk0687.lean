import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 705857 through 706880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval705856 : Range fixed 705856 128 := verified_hot (by decide +kernel)
private theorem interval705984 : Range fixed 705984 128 := verified_hot (by decide +kernel)
private theorem interval706112 : Range fixed 706112 128 := verified_hot (by decide +kernel)
private theorem interval706240 : Range fixed 706240 128 := verified_hot (by decide +kernel)
private theorem interval706368 : Range fixed 706368 128 := verified_hot (by decide +kernel)
private theorem interval706496 : Range fixed 706496 128 := verified_hot (by decide +kernel)
private theorem interval706624 : Range fixed 706624 128 := verified_hot (by decide +kernel)
private theorem interval706752 : Range fixed 706752 128 := verified_hot (by decide +kernel)

theorem page687 : Range fixed 705856 1024 :=
  (((interval705856.append interval705984).append (interval706112.append interval706240)).append ((interval706368.append interval706496).append (interval706624.append interval706752)))

end Sic4.Anchor.Replay.GraphTrace
