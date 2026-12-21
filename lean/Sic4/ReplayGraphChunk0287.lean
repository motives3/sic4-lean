import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 296257 through 297280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval296256 : Range fixed 296256 128 := verified_hot (by decide +kernel)
private theorem interval296384 : Range fixed 296384 128 := verified_hot (by decide +kernel)
private theorem interval296512 : Range fixed 296512 128 := verified_hot (by decide +kernel)
private theorem interval296640 : Range fixed 296640 128 := verified_hot (by decide +kernel)
private theorem interval296768 : Range fixed 296768 128 := verified_hot (by decide +kernel)
private theorem interval296896 : Range fixed 296896 128 := verified_hot (by decide +kernel)
private theorem interval297024 : Range fixed 297024 128 := verified_hot (by decide +kernel)
private theorem interval297152 : Range fixed 297152 128 := verified_hot (by decide +kernel)

theorem page287 : Range fixed 296256 1024 :=
  (((interval296256.append interval296384).append (interval296512.append interval296640)).append ((interval296768.append interval296896).append (interval297024.append interval297152)))

end Sic4.Anchor.Replay.GraphTrace
