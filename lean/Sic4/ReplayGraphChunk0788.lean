import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 809281 through 810304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval809280 : Range fixed 809280 128 := verified_hot (by decide +kernel)
private theorem interval809408 : Range fixed 809408 128 := verified_hot (by decide +kernel)
private theorem interval809536 : Range fixed 809536 128 := verified_hot (by decide +kernel)
private theorem interval809664 : Range fixed 809664 128 := verified_hot (by decide +kernel)
private theorem interval809792 : Range fixed 809792 128 := verified_hot (by decide +kernel)
private theorem interval809920 : Range fixed 809920 128 := verified_hot (by decide +kernel)
private theorem interval810048 : Range fixed 810048 128 := verified_hot (by decide +kernel)
private theorem interval810176 : Range fixed 810176 128 := verified_hot (by decide +kernel)

theorem page788 : Range fixed 809280 1024 :=
  (((interval809280.append interval809408).append (interval809536.append interval809664)).append ((interval809792.append interval809920).append (interval810048.append interval810176)))

end Sic4.Anchor.Replay.GraphTrace
