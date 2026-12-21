import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 861505 through 862528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval861504 : Range fixed 861504 128 := verified_hot (by decide +kernel)
private theorem interval861632 : Range fixed 861632 128 := verified_hot (by decide +kernel)
private theorem interval861760 : Range fixed 861760 128 := verified_hot (by decide +kernel)
private theorem interval861888 : Range fixed 861888 128 := verified_hot (by decide +kernel)
private theorem interval862016 : Range fixed 862016 128 := verified_hot (by decide +kernel)
private theorem interval862144 : Range fixed 862144 128 := verified_hot (by decide +kernel)
private theorem interval862272 : Range fixed 862272 128 := verified_hot (by decide +kernel)
private theorem interval862400 : Range fixed 862400 128 := verified_hot (by decide +kernel)

theorem page839 : Range fixed 861504 1024 :=
  (((interval861504.append interval861632).append (interval861760.append interval861888)).append ((interval862016.append interval862144).append (interval862272.append interval862400)))

end Sic4.Anchor.Replay.GraphTrace
