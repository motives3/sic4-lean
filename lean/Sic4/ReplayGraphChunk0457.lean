import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 470337 through 471360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval470336 : Range fixed 470336 128 := verified_hot (by decide +kernel)
private theorem interval470464 : Range fixed 470464 128 := verified_hot (by decide +kernel)
private theorem interval470592 : Range fixed 470592 128 := verified_hot (by decide +kernel)
private theorem interval470720 : Range fixed 470720 128 := verified_hot (by decide +kernel)
private theorem interval470848 : Range fixed 470848 128 := verified_hot (by decide +kernel)
private theorem interval470976 : Range fixed 470976 128 := verified_hot (by decide +kernel)
private theorem interval471104 : Range fixed 471104 128 := verified_hot (by decide +kernel)
private theorem interval471232 : Range fixed 471232 128 := verified_hot (by decide +kernel)

theorem page457 : Range fixed 470336 1024 :=
  (((interval470336.append interval470464).append (interval470592.append interval470720)).append ((interval470848.append interval470976).append (interval471104.append interval471232)))

end Sic4.Anchor.Replay.GraphTrace
