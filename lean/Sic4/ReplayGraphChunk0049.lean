import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 52545 through 53568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval52544 : Range fixed 52544 128 := verified_hot (by decide +kernel)
private theorem interval52672 : Range fixed 52672 128 := verified_hot (by decide +kernel)
private theorem interval52800 : Range fixed 52800 128 := verified_hot (by decide +kernel)
private theorem interval52928 : Range fixed 52928 128 := verified_hot (by decide +kernel)
private theorem interval53056 : Range fixed 53056 128 := verified_hot (by decide +kernel)
private theorem interval53184 : Range fixed 53184 128 := verified_hot (by decide +kernel)
private theorem interval53312 : Range fixed 53312 128 := verified_hot (by decide +kernel)
private theorem interval53440 : Range fixed 53440 128 := verified_hot (by decide +kernel)

theorem page49 : Range fixed 52544 1024 :=
  (((interval52544.append interval52672).append (interval52800.append interval52928)).append ((interval53056.append interval53184).append (interval53312.append interval53440)))

end Sic4.Anchor.Replay.GraphTrace
