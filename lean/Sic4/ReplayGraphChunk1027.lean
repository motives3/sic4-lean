import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1054017 through 1055040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1054016 : Range fixed 1054016 128 := verified_hot (by decide +kernel)
private theorem interval1054144 : Range fixed 1054144 128 := verified_hot (by decide +kernel)
private theorem interval1054272 : Range fixed 1054272 128 := verified_hot (by decide +kernel)
private theorem interval1054400 : Range fixed 1054400 128 := verified_hot (by decide +kernel)
private theorem interval1054528 : Range fixed 1054528 128 := verified_hot (by decide +kernel)
private theorem interval1054656 : Range fixed 1054656 128 := verified_hot (by decide +kernel)
private theorem interval1054784 : Range fixed 1054784 128 := verified_hot (by decide +kernel)
private theorem interval1054912 : Range fixed 1054912 128 := verified_hot (by decide +kernel)

theorem page1027 : Range fixed 1054016 1024 :=
  (((interval1054016.append interval1054144).append (interval1054272.append interval1054400)).append ((interval1054528.append interval1054656).append (interval1054784.append interval1054912)))

end Sic4.Anchor.Replay.GraphTrace
