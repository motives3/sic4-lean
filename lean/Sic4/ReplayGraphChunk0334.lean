import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 344385 through 345408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval344384 : Range fixed 344384 128 := verified_hot (by decide +kernel)
private theorem interval344512 : Range fixed 344512 128 := verified_hot (by decide +kernel)
private theorem interval344640 : Range fixed 344640 128 := verified_hot (by decide +kernel)
private theorem interval344768 : Range fixed 344768 128 := verified_hot (by decide +kernel)
private theorem interval344896 : Range fixed 344896 128 := verified_hot (by decide +kernel)
private theorem interval345024 : Range fixed 345024 128 := verified_hot (by decide +kernel)
private theorem interval345152 : Range fixed 345152 128 := verified_hot (by decide +kernel)
private theorem interval345280 : Range fixed 345280 128 := verified_hot (by decide +kernel)

theorem page334 : Range fixed 344384 1024 :=
  (((interval344384.append interval344512).append (interval344640.append interval344768)).append ((interval344896.append interval345024).append (interval345152.append interval345280)))

end Sic4.Anchor.Replay.GraphTrace
