import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 502081 through 503104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval502080 : Range fixed 502080 128 := verified_hot (by decide +kernel)
private theorem interval502208 : Range fixed 502208 128 := verified_hot (by decide +kernel)
private theorem interval502336 : Range fixed 502336 128 := verified_hot (by decide +kernel)
private theorem interval502464 : Range fixed 502464 128 := verified_hot (by decide +kernel)
private theorem interval502592 : Range fixed 502592 128 := verified_hot (by decide +kernel)
private theorem interval502720 : Range fixed 502720 128 := verified_hot (by decide +kernel)
private theorem interval502848 : Range fixed 502848 128 := verified_hot (by decide +kernel)
private theorem interval502976 : Range fixed 502976 128 := verified_hot (by decide +kernel)

theorem page488 : Range fixed 502080 1024 :=
  (((interval502080.append interval502208).append (interval502336.append interval502464)).append ((interval502592.append interval502720).append (interval502848.append interval502976)))

end Sic4.Anchor.Replay.GraphTrace
