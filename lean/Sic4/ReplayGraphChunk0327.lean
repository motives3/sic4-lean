import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 337217 through 338240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval337216 : Range fixed 337216 128 := verified_hot (by decide +kernel)
private theorem interval337344 : Range fixed 337344 128 := verified_hot (by decide +kernel)
private theorem interval337472 : Range fixed 337472 128 := verified_hot (by decide +kernel)
private theorem interval337600 : Range fixed 337600 128 := verified_hot (by decide +kernel)
private theorem interval337728 : Range fixed 337728 128 := verified_hot (by decide +kernel)
private theorem interval337856 : Range fixed 337856 128 := verified_hot (by decide +kernel)
private theorem interval337984 : Range fixed 337984 128 := verified_hot (by decide +kernel)
private theorem interval338112 : Range fixed 338112 128 := verified_hot (by decide +kernel)

theorem page327 : Range fixed 337216 1024 :=
  (((interval337216.append interval337344).append (interval337472.append interval337600)).append ((interval337728.append interval337856).append (interval337984.append interval338112)))

end Sic4.Anchor.Replay.GraphTrace
