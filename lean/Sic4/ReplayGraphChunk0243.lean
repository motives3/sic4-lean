import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 251201 through 252224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval251200 : Range fixed 251200 128 := verified_hot (by decide +kernel)
private theorem interval251328 : Range fixed 251328 128 := verified_hot (by decide +kernel)
private theorem interval251456 : Range fixed 251456 128 := verified_hot (by decide +kernel)
private theorem interval251584 : Range fixed 251584 128 := verified_hot (by decide +kernel)
private theorem interval251712 : Range fixed 251712 128 := verified_hot (by decide +kernel)
private theorem interval251840 : Range fixed 251840 128 := verified_hot (by decide +kernel)
private theorem interval251968 : Range fixed 251968 128 := verified_hot (by decide +kernel)
private theorem interval252096 : Range fixed 252096 128 := verified_hot (by decide +kernel)

theorem page243 : Range fixed 251200 1024 :=
  (((interval251200.append interval251328).append (interval251456.append interval251584)).append ((interval251712.append interval251840).append (interval251968.append interval252096)))

end Sic4.Anchor.Replay.GraphTrace
