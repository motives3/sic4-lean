import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 627009 through 628032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval627008 : Range fixed 627008 128 := verified_hot (by decide +kernel)
private theorem interval627136 : Range fixed 627136 128 := verified_hot (by decide +kernel)
private theorem interval627264 : Range fixed 627264 128 := verified_hot (by decide +kernel)
private theorem interval627392 : Range fixed 627392 128 := verified_hot (by decide +kernel)
private theorem interval627520 : Range fixed 627520 128 := verified_hot (by decide +kernel)
private theorem interval627648 : Range fixed 627648 128 := verified_hot (by decide +kernel)
private theorem interval627776 : Range fixed 627776 128 := verified_hot (by decide +kernel)
private theorem interval627904 : Range fixed 627904 128 := verified_hot (by decide +kernel)

theorem page610 : Range fixed 627008 1024 :=
  (((interval627008.append interval627136).append (interval627264.append interval627392)).append ((interval627520.append interval627648).append (interval627776.append interval627904)))

end Sic4.Anchor.Replay.GraphTrace
