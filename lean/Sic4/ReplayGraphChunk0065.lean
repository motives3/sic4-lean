import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 68929 through 69952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval68928 : Range fixed 68928 128 := verified_hot (by decide +kernel)
private theorem interval69056 : Range fixed 69056 128 := verified_hot (by decide +kernel)
private theorem interval69184 : Range fixed 69184 128 := verified_hot (by decide +kernel)
private theorem interval69312 : Range fixed 69312 128 := verified_hot (by decide +kernel)
private theorem interval69440 : Range fixed 69440 128 := verified_hot (by decide +kernel)
private theorem interval69568 : Range fixed 69568 128 := verified_hot (by decide +kernel)
private theorem interval69696 : Range fixed 69696 128 := verified_hot (by decide +kernel)
private theorem interval69824 : Range fixed 69824 128 := verified_hot (by decide +kernel)

theorem page65 : Range fixed 68928 1024 :=
  (((interval68928.append interval69056).append (interval69184.append interval69312)).append ((interval69440.append interval69568).append (interval69696.append interval69824)))

end Sic4.Anchor.Replay.GraphTrace
