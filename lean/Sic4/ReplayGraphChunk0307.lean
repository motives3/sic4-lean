import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 316737 through 317760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval316736 : Range fixed 316736 128 := verified_hot (by decide +kernel)
private theorem interval316864 : Range fixed 316864 128 := verified_hot (by decide +kernel)
private theorem interval316992 : Range fixed 316992 128 := verified_hot (by decide +kernel)
private theorem interval317120 : Range fixed 317120 128 := verified_hot (by decide +kernel)
private theorem interval317248 : Range fixed 317248 128 := verified_hot (by decide +kernel)
private theorem interval317376 : Range fixed 317376 128 := verified_hot (by decide +kernel)
private theorem interval317504 : Range fixed 317504 128 := verified_hot (by decide +kernel)
private theorem interval317632 : Range fixed 317632 128 := verified_hot (by decide +kernel)

theorem page307 : Range fixed 316736 1024 :=
  (((interval316736.append interval316864).append (interval316992.append interval317120)).append ((interval317248.append interval317376).append (interval317504.append interval317632)))

end Sic4.Anchor.Replay.GraphTrace
