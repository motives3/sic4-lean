import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 378177 through 379200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval378176 : Range fixed 378176 128 := verified_hot (by decide +kernel)
private theorem interval378304 : Range fixed 378304 128 := verified_hot (by decide +kernel)
private theorem interval378432 : Range fixed 378432 128 := verified_hot (by decide +kernel)
private theorem interval378560 : Range fixed 378560 128 := verified_hot (by decide +kernel)
private theorem interval378688 : Range fixed 378688 128 := verified_hot (by decide +kernel)
private theorem interval378816 : Range fixed 378816 128 := verified_hot (by decide +kernel)
private theorem interval378944 : Range fixed 378944 128 := verified_hot (by decide +kernel)
private theorem interval379072 : Range fixed 379072 128 := verified_hot (by decide +kernel)

theorem page367 : Range fixed 378176 1024 :=
  (((interval378176.append interval378304).append (interval378432.append interval378560)).append ((interval378688.append interval378816).append (interval378944.append interval379072)))

end Sic4.Anchor.Replay.GraphTrace
