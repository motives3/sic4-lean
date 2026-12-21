import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 567617 through 568640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval567616 : Range fixed 567616 128 := verified_hot (by decide +kernel)
private theorem interval567744 : Range fixed 567744 128 := verified_hot (by decide +kernel)
private theorem interval567872 : Range fixed 567872 128 := verified_hot (by decide +kernel)
private theorem interval568000 : Range fixed 568000 128 := verified_hot (by decide +kernel)
private theorem interval568128 : Range fixed 568128 128 := verified_hot (by decide +kernel)
private theorem interval568256 : Range fixed 568256 128 := verified_hot (by decide +kernel)
private theorem interval568384 : Range fixed 568384 128 := verified_hot (by decide +kernel)
private theorem interval568512 : Range fixed 568512 128 := verified_hot (by decide +kernel)

theorem page552 : Range fixed 567616 1024 :=
  (((interval567616.append interval567744).append (interval567872.append interval568000)).append ((interval568128.append interval568256).append (interval568384.append interval568512)))

end Sic4.Anchor.Replay.GraphTrace
