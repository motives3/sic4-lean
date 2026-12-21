import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 17729 through 18752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval17728 : Range fixed 17728 128 := verified_hot (by decide +kernel)
private theorem interval17856 : Range fixed 17856 128 := verified_hot (by decide +kernel)
private theorem interval17984 : Range fixed 17984 128 := verified_hot (by decide +kernel)
private theorem interval18112 : Range fixed 18112 128 := verified_hot (by decide +kernel)
private theorem interval18240 : Range fixed 18240 128 := verified_hot (by decide +kernel)
private theorem interval18368 : Range fixed 18368 128 := verified_hot (by decide +kernel)
private theorem interval18496 : Range fixed 18496 128 := verified_hot (by decide +kernel)
private theorem interval18624 : Range fixed 18624 128 := verified_hot (by decide +kernel)

theorem page15 : Range fixed 17728 1024 :=
  (((interval17728.append interval17856).append (interval17984.append interval18112)).append ((interval18240.append interval18368).append (interval18496.append interval18624)))

end Sic4.Anchor.Replay.GraphTrace
