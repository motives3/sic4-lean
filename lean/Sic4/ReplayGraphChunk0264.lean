import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 272705 through 273728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval272704 : Range fixed 272704 128 := verified_hot (by decide +kernel)
private theorem interval272832 : Range fixed 272832 128 := verified_hot (by decide +kernel)
private theorem interval272960 : Range fixed 272960 128 := verified_hot (by decide +kernel)
private theorem interval273088 : Range fixed 273088 128 := verified_hot (by decide +kernel)
private theorem interval273216 : Range fixed 273216 128 := verified_hot (by decide +kernel)
private theorem interval273344 : Range fixed 273344 128 := verified_hot (by decide +kernel)
private theorem interval273472 : Range fixed 273472 128 := verified_hot (by decide +kernel)
private theorem interval273600 : Range fixed 273600 128 := verified_hot (by decide +kernel)

theorem page264 : Range fixed 272704 1024 :=
  (((interval272704.append interval272832).append (interval272960.append interval273088)).append ((interval273216.append interval273344).append (interval273472.append interval273600)))

end Sic4.Anchor.Replay.GraphTrace
