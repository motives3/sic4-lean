import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 960833 through 961856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval960832 : Range fixed 960832 128 := verified_hot (by decide +kernel)
private theorem interval960960 : Range fixed 960960 128 := verified_hot (by decide +kernel)
private theorem interval961088 : Range fixed 961088 128 := verified_hot (by decide +kernel)
private theorem interval961216 : Range fixed 961216 128 := verified_hot (by decide +kernel)
private theorem interval961344 : Range fixed 961344 128 := verified_hot (by decide +kernel)
private theorem interval961472 : Range fixed 961472 128 := verified_hot (by decide +kernel)
private theorem interval961600 : Range fixed 961600 128 := verified_hot (by decide +kernel)
private theorem interval961728 : Range fixed 961728 128 := verified_hot (by decide +kernel)

theorem page936 : Range fixed 960832 1024 :=
  (((interval960832.append interval960960).append (interval961088.append interval961216)).append ((interval961344.append interval961472).append (interval961600.append interval961728)))

end Sic4.Anchor.Replay.GraphTrace
