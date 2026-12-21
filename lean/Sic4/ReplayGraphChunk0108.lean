import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 112961 through 113984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval112960 : Range fixed 112960 128 := verified_hot (by decide +kernel)
private theorem interval113088 : Range fixed 113088 128 := verified_hot (by decide +kernel)
private theorem interval113216 : Range fixed 113216 128 := verified_hot (by decide +kernel)
private theorem interval113344 : Range fixed 113344 128 := verified_hot (by decide +kernel)
private theorem interval113472 : Range fixed 113472 128 := verified_hot (by decide +kernel)
private theorem interval113600 : Range fixed 113600 128 := verified_hot (by decide +kernel)
private theorem interval113728 : Range fixed 113728 128 := verified_hot (by decide +kernel)
private theorem interval113856 : Range fixed 113856 128 := verified_hot (by decide +kernel)

theorem page108 : Range fixed 112960 1024 :=
  (((interval112960.append interval113088).append (interval113216.append interval113344)).append ((interval113472.append interval113600).append (interval113728.append interval113856)))

end Sic4.Anchor.Replay.GraphTrace
