import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 431425 through 432448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval431424 : Range fixed 431424 128 := verified_hot (by decide +kernel)
private theorem interval431552 : Range fixed 431552 128 := verified_hot (by decide +kernel)
private theorem interval431680 : Range fixed 431680 128 := verified_hot (by decide +kernel)
private theorem interval431808 : Range fixed 431808 128 := verified_hot (by decide +kernel)
private theorem interval431936 : Range fixed 431936 128 := verified_hot (by decide +kernel)
private theorem interval432064 : Range fixed 432064 128 := verified_hot (by decide +kernel)
private theorem interval432192 : Range fixed 432192 128 := verified_hot (by decide +kernel)
private theorem interval432320 : Range fixed 432320 128 := verified_hot (by decide +kernel)

theorem page419 : Range fixed 431424 1024 :=
  (((interval431424.append interval431552).append (interval431680.append interval431808)).append ((interval431936.append interval432064).append (interval432192.append interval432320)))

end Sic4.Anchor.Replay.GraphTrace
