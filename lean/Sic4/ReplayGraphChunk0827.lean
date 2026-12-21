import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 849217 through 850240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval849216 : Range fixed 849216 128 := verified_hot (by decide +kernel)
private theorem interval849344 : Range fixed 849344 128 := verified_hot (by decide +kernel)
private theorem interval849472 : Range fixed 849472 128 := verified_hot (by decide +kernel)
private theorem interval849600 : Range fixed 849600 128 := verified_hot (by decide +kernel)
private theorem interval849728 : Range fixed 849728 128 := verified_hot (by decide +kernel)
private theorem interval849856 : Range fixed 849856 128 := verified_hot (by decide +kernel)
private theorem interval849984 : Range fixed 849984 128 := verified_hot (by decide +kernel)
private theorem interval850112 : Range fixed 850112 128 := verified_hot (by decide +kernel)

theorem page827 : Range fixed 849216 1024 :=
  (((interval849216.append interval849344).append (interval849472.append interval849600)).append ((interval849728.append interval849856).append (interval849984.append interval850112)))

end Sic4.Anchor.Replay.GraphTrace
