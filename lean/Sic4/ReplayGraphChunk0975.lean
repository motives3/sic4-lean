import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1000769 through 1001792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1000768 : Range fixed 1000768 128 := verified_hot (by decide +kernel)
private theorem interval1000896 : Range fixed 1000896 128 := verified_hot (by decide +kernel)
private theorem interval1001024 : Range fixed 1001024 128 := verified_hot (by decide +kernel)
private theorem interval1001152 : Range fixed 1001152 128 := verified_hot (by decide +kernel)
private theorem interval1001280 : Range fixed 1001280 128 := verified_hot (by decide +kernel)
private theorem interval1001408 : Range fixed 1001408 128 := verified_hot (by decide +kernel)
private theorem interval1001536 : Range fixed 1001536 128 := verified_hot (by decide +kernel)
private theorem interval1001664 : Range fixed 1001664 128 := verified_hot (by decide +kernel)

theorem page975 : Range fixed 1000768 1024 :=
  (((interval1000768.append interval1000896).append (interval1001024.append interval1001152)).append ((interval1001280.append interval1001408).append (interval1001536.append interval1001664)))

end Sic4.Anchor.Replay.GraphTrace
