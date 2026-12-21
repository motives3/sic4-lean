import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 838977 through 840000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval838976 : Range fixed 838976 128 := verified_hot (by decide +kernel)
private theorem interval839104 : Range fixed 839104 128 := verified_hot (by decide +kernel)
private theorem interval839232 : Range fixed 839232 128 := verified_hot (by decide +kernel)
private theorem interval839360 : Range fixed 839360 128 := verified_hot (by decide +kernel)
private theorem interval839488 : Range fixed 839488 128 := verified_hot (by decide +kernel)
private theorem interval839616 : Range fixed 839616 128 := verified_hot (by decide +kernel)
private theorem interval839744 : Range fixed 839744 128 := verified_hot (by decide +kernel)
private theorem interval839872 : Range fixed 839872 128 := verified_hot (by decide +kernel)

theorem page817 : Range fixed 838976 1024 :=
  (((interval838976.append interval839104).append (interval839232.append interval839360)).append ((interval839488.append interval839616).append (interval839744.append interval839872)))

end Sic4.Anchor.Replay.GraphTrace
