import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 718145 through 719168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval718144 : Range fixed 718144 128 := verified_hot (by decide +kernel)
private theorem interval718272 : Range fixed 718272 128 := verified_hot (by decide +kernel)
private theorem interval718400 : Range fixed 718400 128 := verified_hot (by decide +kernel)
private theorem interval718528 : Range fixed 718528 128 := verified_hot (by decide +kernel)
private theorem interval718656 : Range fixed 718656 128 := verified_hot (by decide +kernel)
private theorem interval718784 : Range fixed 718784 128 := verified_hot (by decide +kernel)
private theorem interval718912 : Range fixed 718912 128 := verified_hot (by decide +kernel)
private theorem interval719040 : Range fixed 719040 128 := verified_hot (by decide +kernel)

theorem page699 : Range fixed 718144 1024 :=
  (((interval718144.append interval718272).append (interval718400.append interval718528)).append ((interval718656.append interval718784).append (interval718912.append interval719040)))

end Sic4.Anchor.Replay.GraphTrace
