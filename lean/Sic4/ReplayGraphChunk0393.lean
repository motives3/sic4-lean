import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 404801 through 405824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval404800 : Range fixed 404800 128 := verified_hot (by decide +kernel)
private theorem interval404928 : Range fixed 404928 128 := verified_hot (by decide +kernel)
private theorem interval405056 : Range fixed 405056 128 := verified_hot (by decide +kernel)
private theorem interval405184 : Range fixed 405184 128 := verified_hot (by decide +kernel)
private theorem interval405312 : Range fixed 405312 128 := verified_hot (by decide +kernel)
private theorem interval405440 : Range fixed 405440 128 := verified_hot (by decide +kernel)
private theorem interval405568 : Range fixed 405568 128 := verified_hot (by decide +kernel)
private theorem interval405696 : Range fixed 405696 128 := verified_hot (by decide +kernel)

theorem page393 : Range fixed 404800 1024 :=
  (((interval404800.append interval404928).append (interval405056.append interval405184)).append ((interval405312.append interval405440).append (interval405568.append interval405696)))

end Sic4.Anchor.Replay.GraphTrace
