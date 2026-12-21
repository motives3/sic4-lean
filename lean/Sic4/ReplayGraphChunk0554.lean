import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 569665 through 570688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval569664 : Range fixed 569664 128 := verified_hot (by decide +kernel)
private theorem interval569792 : Range fixed 569792 128 := verified_hot (by decide +kernel)
private theorem interval569920 : Range fixed 569920 128 := verified_hot (by decide +kernel)
private theorem interval570048 : Range fixed 570048 128 := verified_hot (by decide +kernel)
private theorem interval570176 : Range fixed 570176 128 := verified_hot (by decide +kernel)
private theorem interval570304 : Range fixed 570304 128 := verified_hot (by decide +kernel)
private theorem interval570432 : Range fixed 570432 128 := verified_hot (by decide +kernel)
private theorem interval570560 : Range fixed 570560 128 := verified_hot (by decide +kernel)

theorem page554 : Range fixed 569664 1024 :=
  (((interval569664.append interval569792).append (interval569920.append interval570048)).append ((interval570176.append interval570304).append (interval570432.append interval570560)))

end Sic4.Anchor.Replay.GraphTrace
