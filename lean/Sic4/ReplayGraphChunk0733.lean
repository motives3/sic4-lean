import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 752961 through 753984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval752960 : Range fixed 752960 128 := verified_hot (by decide +kernel)
private theorem interval753088 : Range fixed 753088 128 := verified_hot (by decide +kernel)
private theorem interval753216 : Range fixed 753216 128 := verified_hot (by decide +kernel)
private theorem interval753344 : Range fixed 753344 128 := verified_hot (by decide +kernel)
private theorem interval753472 : Range fixed 753472 128 := verified_hot (by decide +kernel)
private theorem interval753600 : Range fixed 753600 128 := verified_hot (by decide +kernel)
private theorem interval753728 : Range fixed 753728 128 := verified_hot (by decide +kernel)
private theorem interval753856 : Range fixed 753856 128 := verified_hot (by decide +kernel)

theorem page733 : Range fixed 752960 1024 :=
  (((interval752960.append interval753088).append (interval753216.append interval753344)).append ((interval753472.append interval753600).append (interval753728.append interval753856)))

end Sic4.Anchor.Replay.GraphTrace
