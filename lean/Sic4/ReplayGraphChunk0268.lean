import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 276801 through 277824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval276800 : Range fixed 276800 128 := verified_hot (by decide +kernel)
private theorem interval276928 : Range fixed 276928 128 := verified_hot (by decide +kernel)
private theorem interval277056 : Range fixed 277056 128 := verified_hot (by decide +kernel)
private theorem interval277184 : Range fixed 277184 128 := verified_hot (by decide +kernel)
private theorem interval277312 : Range fixed 277312 128 := verified_hot (by decide +kernel)
private theorem interval277440 : Range fixed 277440 128 := verified_hot (by decide +kernel)
private theorem interval277568 : Range fixed 277568 128 := verified_hot (by decide +kernel)
private theorem interval277696 : Range fixed 277696 128 := verified_hot (by decide +kernel)

theorem page268 : Range fixed 276800 1024 :=
  (((interval276800.append interval276928).append (interval277056.append interval277184)).append ((interval277312.append interval277440).append (interval277568.append interval277696)))

end Sic4.Anchor.Replay.GraphTrace
