import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 537921 through 538944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval537920 : Range fixed 537920 128 := verified_hot (by decide +kernel)
private theorem interval538048 : Range fixed 538048 128 := verified_hot (by decide +kernel)
private theorem interval538176 : Range fixed 538176 128 := verified_hot (by decide +kernel)
private theorem interval538304 : Range fixed 538304 128 := verified_hot (by decide +kernel)
private theorem interval538432 : Range fixed 538432 128 := verified_hot (by decide +kernel)
private theorem interval538560 : Range fixed 538560 128 := verified_hot (by decide +kernel)
private theorem interval538688 : Range fixed 538688 128 := verified_hot (by decide +kernel)
private theorem interval538816 : Range fixed 538816 128 := verified_hot (by decide +kernel)

theorem page523 : Range fixed 537920 1024 :=
  (((interval537920.append interval538048).append (interval538176.append interval538304)).append ((interval538432.append interval538560).append (interval538688.append interval538816)))

end Sic4.Anchor.Replay.GraphTrace
