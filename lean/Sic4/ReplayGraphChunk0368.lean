import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 379201 through 380224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval379200 : Range fixed 379200 128 := verified_hot (by decide +kernel)
private theorem interval379328 : Range fixed 379328 128 := verified_hot (by decide +kernel)
private theorem interval379456 : Range fixed 379456 128 := verified_hot (by decide +kernel)
private theorem interval379584 : Range fixed 379584 128 := verified_hot (by decide +kernel)
private theorem interval379712 : Range fixed 379712 128 := verified_hot (by decide +kernel)
private theorem interval379840 : Range fixed 379840 128 := verified_hot (by decide +kernel)
private theorem interval379968 : Range fixed 379968 128 := verified_hot (by decide +kernel)
private theorem interval380096 : Range fixed 380096 128 := verified_hot (by decide +kernel)

theorem page368 : Range fixed 379200 1024 :=
  (((interval379200.append interval379328).append (interval379456.append interval379584)).append ((interval379712.append interval379840).append (interval379968.append interval380096)))

end Sic4.Anchor.Replay.GraphTrace
