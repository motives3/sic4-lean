import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 814401 through 815424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval814400 : Range fixed 814400 128 := verified_hot (by decide +kernel)
private theorem interval814528 : Range fixed 814528 128 := verified_hot (by decide +kernel)
private theorem interval814656 : Range fixed 814656 128 := verified_hot (by decide +kernel)
private theorem interval814784 : Range fixed 814784 128 := verified_hot (by decide +kernel)
private theorem interval814912 : Range fixed 814912 128 := verified_hot (by decide +kernel)
private theorem interval815040 : Range fixed 815040 128 := verified_hot (by decide +kernel)
private theorem interval815168 : Range fixed 815168 128 := verified_hot (by decide +kernel)
private theorem interval815296 : Range fixed 815296 128 := verified_hot (by decide +kernel)

theorem page793 : Range fixed 814400 1024 :=
  (((interval814400.append interval814528).append (interval814656.append interval814784)).append ((interval814912.append interval815040).append (interval815168.append interval815296)))

end Sic4.Anchor.Replay.GraphTrace
