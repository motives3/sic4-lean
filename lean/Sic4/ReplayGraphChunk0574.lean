import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 590145 through 591168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval590144 : Range fixed 590144 128 := verified_hot (by decide +kernel)
private theorem interval590272 : Range fixed 590272 128 := verified_hot (by decide +kernel)
private theorem interval590400 : Range fixed 590400 128 := verified_hot (by decide +kernel)
private theorem interval590528 : Range fixed 590528 128 := verified_hot (by decide +kernel)
private theorem interval590656 : Range fixed 590656 128 := verified_hot (by decide +kernel)
private theorem interval590784 : Range fixed 590784 128 := verified_hot (by decide +kernel)
private theorem interval590912 : Range fixed 590912 128 := verified_hot (by decide +kernel)
private theorem interval591040 : Range fixed 591040 128 := verified_hot (by decide +kernel)

theorem page574 : Range fixed 590144 1024 :=
  (((interval590144.append interval590272).append (interval590400.append interval590528)).append ((interval590656.append interval590784).append (interval590912.append interval591040)))

end Sic4.Anchor.Replay.GraphTrace
