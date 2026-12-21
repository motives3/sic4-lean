import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 513345 through 514368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval513344 : Range fixed 513344 128 := verified_hot (by decide +kernel)
private theorem interval513472 : Range fixed 513472 128 := verified_hot (by decide +kernel)
private theorem interval513600 : Range fixed 513600 128 := verified_hot (by decide +kernel)
private theorem interval513728 : Range fixed 513728 128 := verified_hot (by decide +kernel)
private theorem interval513856 : Range fixed 513856 128 := verified_hot (by decide +kernel)
private theorem interval513984 : Range fixed 513984 128 := verified_hot (by decide +kernel)
private theorem interval514112 : Range fixed 514112 128 := verified_hot (by decide +kernel)
private theorem interval514240 : Range fixed 514240 128 := verified_hot (by decide +kernel)

theorem page499 : Range fixed 513344 1024 :=
  (((interval513344.append interval513472).append (interval513600.append interval513728)).append ((interval513856.append interval513984).append (interval514112.append interval514240)))

end Sic4.Anchor.Replay.GraphTrace
