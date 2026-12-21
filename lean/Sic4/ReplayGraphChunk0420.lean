import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 432449 through 433472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval432448 : Range fixed 432448 128 := verified_hot (by decide +kernel)
private theorem interval432576 : Range fixed 432576 128 := verified_hot (by decide +kernel)
private theorem interval432704 : Range fixed 432704 128 := verified_hot (by decide +kernel)
private theorem interval432832 : Range fixed 432832 128 := verified_hot (by decide +kernel)
private theorem interval432960 : Range fixed 432960 128 := verified_hot (by decide +kernel)
private theorem interval433088 : Range fixed 433088 128 := verified_hot (by decide +kernel)
private theorem interval433216 : Range fixed 433216 128 := verified_hot (by decide +kernel)
private theorem interval433344 : Range fixed 433344 128 := verified_hot (by decide +kernel)

theorem page420 : Range fixed 432448 1024 :=
  (((interval432448.append interval432576).append (interval432704.append interval432832)).append ((interval432960.append interval433088).append (interval433216.append interval433344)))

end Sic4.Anchor.Replay.GraphTrace
