import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 451905 through 452928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval451904 : Range fixed 451904 128 := verified_hot (by decide +kernel)
private theorem interval452032 : Range fixed 452032 128 := verified_hot (by decide +kernel)
private theorem interval452160 : Range fixed 452160 128 := verified_hot (by decide +kernel)
private theorem interval452288 : Range fixed 452288 128 := verified_hot (by decide +kernel)
private theorem interval452416 : Range fixed 452416 128 := verified_hot (by decide +kernel)
private theorem interval452544 : Range fixed 452544 128 := verified_hot (by decide +kernel)
private theorem interval452672 : Range fixed 452672 128 := verified_hot (by decide +kernel)
private theorem interval452800 : Range fixed 452800 128 := verified_hot (by decide +kernel)

theorem page439 : Range fixed 451904 1024 :=
  (((interval451904.append interval452032).append (interval452160.append interval452288)).append ((interval452416.append interval452544).append (interval452672.append interval452800)))

end Sic4.Anchor.Replay.GraphTrace
