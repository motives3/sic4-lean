import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 195905 through 196928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval195904 : Range fixed 195904 128 := verified_hot (by decide +kernel)
private theorem interval196032 : Range fixed 196032 128 := verified_hot (by decide +kernel)
private theorem interval196160 : Range fixed 196160 128 := verified_hot (by decide +kernel)
private theorem interval196288 : Range fixed 196288 128 := verified_hot (by decide +kernel)
private theorem interval196416 : Range fixed 196416 128 := verified_hot (by decide +kernel)
private theorem interval196544 : Range fixed 196544 128 := verified_hot (by decide +kernel)
private theorem interval196672 : Range fixed 196672 128 := verified_hot (by decide +kernel)
private theorem interval196800 : Range fixed 196800 128 := verified_hot (by decide +kernel)

theorem page189 : Range fixed 195904 1024 :=
  (((interval195904.append interval196032).append (interval196160.append interval196288)).append ((interval196416.append interval196544).append (interval196672.append interval196800)))

end Sic4.Anchor.Replay.GraphTrace
