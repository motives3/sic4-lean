import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 465217 through 466240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval465216 : Range fixed 465216 128 := verified_hot (by decide +kernel)
private theorem interval465344 : Range fixed 465344 128 := verified_hot (by decide +kernel)
private theorem interval465472 : Range fixed 465472 128 := verified_hot (by decide +kernel)
private theorem interval465600 : Range fixed 465600 128 := verified_hot (by decide +kernel)
private theorem interval465728 : Range fixed 465728 128 := verified_hot (by decide +kernel)
private theorem interval465856 : Range fixed 465856 128 := verified_hot (by decide +kernel)
private theorem interval465984 : Range fixed 465984 128 := verified_hot (by decide +kernel)
private theorem interval466112 : Range fixed 466112 128 := verified_hot (by decide +kernel)

theorem page452 : Range fixed 465216 1024 :=
  (((interval465216.append interval465344).append (interval465472.append interval465600)).append ((interval465728.append interval465856).append (interval465984.append interval466112)))

end Sic4.Anchor.Replay.GraphTrace
