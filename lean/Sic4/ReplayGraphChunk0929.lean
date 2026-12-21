import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 953665 through 954688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval953664 : Range fixed 953664 128 := verified_hot (by decide +kernel)
private theorem interval953792 : Range fixed 953792 128 := verified_hot (by decide +kernel)
private theorem interval953920 : Range fixed 953920 128 := verified_hot (by decide +kernel)
private theorem interval954048 : Range fixed 954048 128 := verified_hot (by decide +kernel)
private theorem interval954176 : Range fixed 954176 128 := verified_hot (by decide +kernel)
private theorem interval954304 : Range fixed 954304 128 := verified_hot (by decide +kernel)
private theorem interval954432 : Range fixed 954432 128 := verified_hot (by decide +kernel)
private theorem interval954560 : Range fixed 954560 128 := verified_hot (by decide +kernel)

theorem page929 : Range fixed 953664 1024 :=
  (((interval953664.append interval953792).append (interval953920.append interval954048)).append ((interval954176.append interval954304).append (interval954432.append interval954560)))

end Sic4.Anchor.Replay.GraphTrace
