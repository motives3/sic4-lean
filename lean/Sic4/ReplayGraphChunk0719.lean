import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 738625 through 739648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval738624 : Range fixed 738624 128 := verified_hot (by decide +kernel)
private theorem interval738752 : Range fixed 738752 128 := verified_hot (by decide +kernel)
private theorem interval738880 : Range fixed 738880 128 := verified_hot (by decide +kernel)
private theorem interval739008 : Range fixed 739008 128 := verified_hot (by decide +kernel)
private theorem interval739136 : Range fixed 739136 128 := verified_hot (by decide +kernel)
private theorem interval739264 : Range fixed 739264 128 := verified_hot (by decide +kernel)
private theorem interval739392 : Range fixed 739392 128 := verified_hot (by decide +kernel)
private theorem interval739520 : Range fixed 739520 128 := verified_hot (by decide +kernel)

theorem page719 : Range fixed 738624 1024 :=
  (((interval738624.append interval738752).append (interval738880.append interval739008)).append ((interval739136.append interval739264).append (interval739392.append interval739520)))

end Sic4.Anchor.Replay.GraphTrace
