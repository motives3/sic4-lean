import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1052993 through 1054016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1052992 : Range fixed 1052992 128 := verified_hot (by decide +kernel)
private theorem interval1053120 : Range fixed 1053120 128 := verified_hot (by decide +kernel)
private theorem interval1053248 : Range fixed 1053248 128 := verified_hot (by decide +kernel)
private theorem interval1053376 : Range fixed 1053376 128 := verified_hot (by decide +kernel)
private theorem interval1053504 : Range fixed 1053504 128 := verified_hot (by decide +kernel)
private theorem interval1053632 : Range fixed 1053632 128 := verified_hot (by decide +kernel)
private theorem interval1053760 : Range fixed 1053760 128 := verified_hot (by decide +kernel)
private theorem interval1053888 : Range fixed 1053888 128 := verified_hot (by decide +kernel)

theorem page1026 : Range fixed 1052992 1024 :=
  (((interval1052992.append interval1053120).append (interval1053248.append interval1053376)).append ((interval1053504.append interval1053632).append (interval1053760.append interval1053888)))

end Sic4.Anchor.Replay.GraphTrace
