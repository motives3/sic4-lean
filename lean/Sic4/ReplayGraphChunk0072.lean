import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 76097 through 77120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval76096 : Range fixed 76096 128 := verified_hot (by decide +kernel)
private theorem interval76224 : Range fixed 76224 128 := verified_hot (by decide +kernel)
private theorem interval76352 : Range fixed 76352 128 := verified_hot (by decide +kernel)
private theorem interval76480 : Range fixed 76480 128 := verified_hot (by decide +kernel)
private theorem interval76608 : Range fixed 76608 128 := verified_hot (by decide +kernel)
private theorem interval76736 : Range fixed 76736 128 := verified_hot (by decide +kernel)
private theorem interval76864 : Range fixed 76864 128 := verified_hot (by decide +kernel)
private theorem interval76992 : Range fixed 76992 128 := verified_hot (by decide +kernel)

theorem page72 : Range fixed 76096 1024 :=
  (((interval76096.append interval76224).append (interval76352.append interval76480)).append ((interval76608.append interval76736).append (interval76864.append interval76992)))

end Sic4.Anchor.Replay.GraphTrace
