import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 427329 through 428352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval427328 : Range fixed 427328 128 := verified_hot (by decide +kernel)
private theorem interval427456 : Range fixed 427456 128 := verified_hot (by decide +kernel)
private theorem interval427584 : Range fixed 427584 128 := verified_hot (by decide +kernel)
private theorem interval427712 : Range fixed 427712 128 := verified_hot (by decide +kernel)
private theorem interval427840 : Range fixed 427840 128 := verified_hot (by decide +kernel)
private theorem interval427968 : Range fixed 427968 128 := verified_hot (by decide +kernel)
private theorem interval428096 : Range fixed 428096 128 := verified_hot (by decide +kernel)
private theorem interval428224 : Range fixed 428224 128 := verified_hot (by decide +kernel)

theorem page415 : Range fixed 427328 1024 :=
  (((interval427328.append interval427456).append (interval427584.append interval427712)).append ((interval427840.append interval427968).append (interval428096.append interval428224)))

end Sic4.Anchor.Replay.GraphTrace
