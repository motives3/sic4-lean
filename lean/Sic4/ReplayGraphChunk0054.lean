import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 57665 through 58688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval57664 : Range fixed 57664 128 := verified_hot (by decide +kernel)
private theorem interval57792 : Range fixed 57792 128 := verified_hot (by decide +kernel)
private theorem interval57920 : Range fixed 57920 128 := verified_hot (by decide +kernel)
private theorem interval58048 : Range fixed 58048 128 := verified_hot (by decide +kernel)
private theorem interval58176 : Range fixed 58176 128 := verified_hot (by decide +kernel)
private theorem interval58304 : Range fixed 58304 128 := verified_hot (by decide +kernel)
private theorem interval58432 : Range fixed 58432 128 := verified_hot (by decide +kernel)
private theorem interval58560 : Range fixed 58560 128 := verified_hot (by decide +kernel)

theorem page54 : Range fixed 57664 1024 :=
  (((interval57664.append interval57792).append (interval57920.append interval58048)).append ((interval58176.append interval58304).append (interval58432.append interval58560)))

end Sic4.Anchor.Replay.GraphTrace
