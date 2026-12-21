import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 129345 through 130368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval129344 : Range fixed 129344 128 := verified_hot (by decide +kernel)
private theorem interval129472 : Range fixed 129472 128 := verified_hot (by decide +kernel)
private theorem interval129600 : Range fixed 129600 128 := verified_hot (by decide +kernel)
private theorem interval129728 : Range fixed 129728 128 := verified_hot (by decide +kernel)
private theorem interval129856 : Range fixed 129856 128 := verified_hot (by decide +kernel)
private theorem interval129984 : Range fixed 129984 128 := verified_hot (by decide +kernel)
private theorem interval130112 : Range fixed 130112 128 := verified_hot (by decide +kernel)
private theorem interval130240 : Range fixed 130240 128 := verified_hot (by decide +kernel)

theorem page124 : Range fixed 129344 1024 :=
  (((interval129344.append interval129472).append (interval129600.append interval129728)).append ((interval129856.append interval129984).append (interval130112.append interval130240)))

end Sic4.Anchor.Replay.GraphTrace
