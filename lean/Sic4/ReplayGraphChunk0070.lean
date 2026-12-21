import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 74049 through 75072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval74048 : Range fixed 74048 128 := verified_hot (by decide +kernel)
private theorem interval74176 : Range fixed 74176 128 := verified_hot (by decide +kernel)
private theorem interval74304 : Range fixed 74304 128 := verified_hot (by decide +kernel)
private theorem interval74432 : Range fixed 74432 128 := verified_hot (by decide +kernel)
private theorem interval74560 : Range fixed 74560 128 := verified_hot (by decide +kernel)
private theorem interval74688 : Range fixed 74688 128 := verified_hot (by decide +kernel)
private theorem interval74816 : Range fixed 74816 128 := verified_hot (by decide +kernel)
private theorem interval74944 : Range fixed 74944 128 := verified_hot (by decide +kernel)

theorem page70 : Range fixed 74048 1024 :=
  (((interval74048.append interval74176).append (interval74304.append interval74432)).append ((interval74560.append interval74688).append (interval74816.append interval74944)))

end Sic4.Anchor.Replay.GraphTrace
