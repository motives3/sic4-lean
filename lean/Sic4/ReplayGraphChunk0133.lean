import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 138561 through 139584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval138560 : Range fixed 138560 128 := verified_hot (by decide +kernel)
private theorem interval138688 : Range fixed 138688 128 := verified_hot (by decide +kernel)
private theorem interval138816 : Range fixed 138816 128 := verified_hot (by decide +kernel)
private theorem interval138944 : Range fixed 138944 128 := verified_hot (by decide +kernel)
private theorem interval139072 : Range fixed 139072 128 := verified_hot (by decide +kernel)
private theorem interval139200 : Range fixed 139200 128 := verified_hot (by decide +kernel)
private theorem interval139328 : Range fixed 139328 128 := verified_hot (by decide +kernel)
private theorem interval139456 : Range fixed 139456 128 := verified_hot (by decide +kernel)

theorem page133 : Range fixed 138560 1024 :=
  (((interval138560.append interval138688).append (interval138816.append interval138944)).append ((interval139072.append interval139200).append (interval139328.append interval139456)))

end Sic4.Anchor.Replay.GraphTrace
