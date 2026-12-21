import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 636225 through 637248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval636224 : Range fixed 636224 128 := verified_hot (by decide +kernel)
private theorem interval636352 : Range fixed 636352 128 := verified_hot (by decide +kernel)
private theorem interval636480 : Range fixed 636480 128 := verified_hot (by decide +kernel)
private theorem interval636608 : Range fixed 636608 128 := verified_hot (by decide +kernel)
private theorem interval636736 : Range fixed 636736 128 := verified_hot (by decide +kernel)
private theorem interval636864 : Range fixed 636864 128 := verified_hot (by decide +kernel)
private theorem interval636992 : Range fixed 636992 128 := verified_hot (by decide +kernel)
private theorem interval637120 : Range fixed 637120 128 := verified_hot (by decide +kernel)

theorem page619 : Range fixed 636224 1024 :=
  (((interval636224.append interval636352).append (interval636480.append interval636608)).append ((interval636736.append interval636864).append (interval636992.append interval637120)))

end Sic4.Anchor.Replay.GraphTrace
