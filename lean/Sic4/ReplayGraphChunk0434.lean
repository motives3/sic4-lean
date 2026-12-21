import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 446785 through 447808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval446784 : Range fixed 446784 128 := verified_hot (by decide +kernel)
private theorem interval446912 : Range fixed 446912 128 := verified_hot (by decide +kernel)
private theorem interval447040 : Range fixed 447040 128 := verified_hot (by decide +kernel)
private theorem interval447168 : Range fixed 447168 128 := verified_hot (by decide +kernel)
private theorem interval447296 : Range fixed 447296 128 := verified_hot (by decide +kernel)
private theorem interval447424 : Range fixed 447424 128 := verified_hot (by decide +kernel)
private theorem interval447552 : Range fixed 447552 128 := verified_hot (by decide +kernel)
private theorem interval447680 : Range fixed 447680 128 := verified_hot (by decide +kernel)

theorem page434 : Range fixed 446784 1024 :=
  (((interval446784.append interval446912).append (interval447040.append interval447168)).append ((interval447296.append interval447424).append (interval447552.append interval447680)))

end Sic4.Anchor.Replay.GraphTrace
