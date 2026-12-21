import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 328001 through 329024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval328000 : Range fixed 328000 128 := verified_hot (by decide +kernel)
private theorem interval328128 : Range fixed 328128 128 := verified_hot (by decide +kernel)
private theorem interval328256 : Range fixed 328256 128 := verified_hot (by decide +kernel)
private theorem interval328384 : Range fixed 328384 128 := verified_hot (by decide +kernel)
private theorem interval328512 : Range fixed 328512 128 := verified_hot (by decide +kernel)
private theorem interval328640 : Range fixed 328640 128 := verified_hot (by decide +kernel)
private theorem interval328768 : Range fixed 328768 128 := verified_hot (by decide +kernel)
private theorem interval328896 : Range fixed 328896 128 := verified_hot (by decide +kernel)

theorem page318 : Range fixed 328000 1024 :=
  (((interval328000.append interval328128).append (interval328256.append interval328384)).append ((interval328512.append interval328640).append (interval328768.append interval328896)))

end Sic4.Anchor.Replay.GraphTrace
