import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 624961 through 625984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval624960 : Range fixed 624960 128 := verified_hot (by decide +kernel)
private theorem interval625088 : Range fixed 625088 128 := verified_hot (by decide +kernel)
private theorem interval625216 : Range fixed 625216 128 := verified_hot (by decide +kernel)
private theorem interval625344 : Range fixed 625344 128 := verified_hot (by decide +kernel)
private theorem interval625472 : Range fixed 625472 128 := verified_hot (by decide +kernel)
private theorem interval625600 : Range fixed 625600 128 := verified_hot (by decide +kernel)
private theorem interval625728 : Range fixed 625728 128 := verified_hot (by decide +kernel)
private theorem interval625856 : Range fixed 625856 128 := verified_hot (by decide +kernel)

theorem page608 : Range fixed 624960 1024 :=
  (((interval624960.append interval625088).append (interval625216.append interval625344)).append ((interval625472.append interval625600).append (interval625728.append interval625856)))

end Sic4.Anchor.Replay.GraphTrace
