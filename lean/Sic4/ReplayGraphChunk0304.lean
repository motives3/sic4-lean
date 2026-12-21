import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 313665 through 314688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval313664 : Range fixed 313664 128 := verified_hot (by decide +kernel)
private theorem interval313792 : Range fixed 313792 128 := verified_hot (by decide +kernel)
private theorem interval313920 : Range fixed 313920 128 := verified_hot (by decide +kernel)
private theorem interval314048 : Range fixed 314048 128 := verified_hot (by decide +kernel)
private theorem interval314176 : Range fixed 314176 128 := verified_hot (by decide +kernel)
private theorem interval314304 : Range fixed 314304 128 := verified_hot (by decide +kernel)
private theorem interval314432 : Range fixed 314432 128 := verified_hot (by decide +kernel)
private theorem interval314560 : Range fixed 314560 128 := verified_hot (by decide +kernel)

theorem page304 : Range fixed 313664 1024 :=
  (((interval313664.append interval313792).append (interval313920.append interval314048)).append ((interval314176.append interval314304).append (interval314432.append interval314560)))

end Sic4.Anchor.Replay.GraphTrace
