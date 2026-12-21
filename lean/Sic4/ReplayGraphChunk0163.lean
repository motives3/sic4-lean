import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 169281 through 170304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval169280 : Range fixed 169280 128 := verified_hot (by decide +kernel)
private theorem interval169408 : Range fixed 169408 128 := verified_hot (by decide +kernel)
private theorem interval169536 : Range fixed 169536 128 := verified_hot (by decide +kernel)
private theorem interval169664 : Range fixed 169664 128 := verified_hot (by decide +kernel)
private theorem interval169792 : Range fixed 169792 128 := verified_hot (by decide +kernel)
private theorem interval169920 : Range fixed 169920 128 := verified_hot (by decide +kernel)
private theorem interval170048 : Range fixed 170048 128 := verified_hot (by decide +kernel)
private theorem interval170176 : Range fixed 170176 128 := verified_hot (by decide +kernel)

theorem page163 : Range fixed 169280 1024 :=
  (((interval169280.append interval169408).append (interval169536.append interval169664)).append ((interval169792.append interval169920).append (interval170048.append interval170176)))

end Sic4.Anchor.Replay.GraphTrace
