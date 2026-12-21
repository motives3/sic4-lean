import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 863553 through 864576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval863552 : Range fixed 863552 128 := verified_hot (by decide +kernel)
private theorem interval863680 : Range fixed 863680 128 := verified_hot (by decide +kernel)
private theorem interval863808 : Range fixed 863808 128 := verified_hot (by decide +kernel)
private theorem interval863936 : Range fixed 863936 128 := verified_hot (by decide +kernel)
private theorem interval864064 : Range fixed 864064 128 := verified_hot (by decide +kernel)
private theorem interval864192 : Range fixed 864192 128 := verified_hot (by decide +kernel)
private theorem interval864320 : Range fixed 864320 128 := verified_hot (by decide +kernel)
private theorem interval864448 : Range fixed 864448 128 := verified_hot (by decide +kernel)

theorem page841 : Range fixed 863552 1024 :=
  (((interval863552.append interval863680).append (interval863808.append interval863936)).append ((interval864064.append interval864192).append (interval864320.append interval864448)))

end Sic4.Anchor.Replay.GraphTrace
