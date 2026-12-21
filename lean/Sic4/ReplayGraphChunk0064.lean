import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 67905 through 68928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval67904 : Range fixed 67904 128 := verified_hot (by decide +kernel)
private theorem interval68032 : Range fixed 68032 128 := verified_hot (by decide +kernel)
private theorem interval68160 : Range fixed 68160 128 := verified_hot (by decide +kernel)
private theorem interval68288 : Range fixed 68288 128 := verified_hot (by decide +kernel)
private theorem interval68416 : Range fixed 68416 128 := verified_hot (by decide +kernel)
private theorem interval68544 : Range fixed 68544 128 := verified_hot (by decide +kernel)
private theorem interval68672 : Range fixed 68672 128 := verified_hot (by decide +kernel)
private theorem interval68800 : Range fixed 68800 128 := verified_hot (by decide +kernel)

theorem page64 : Range fixed 67904 1024 :=
  (((interval67904.append interval68032).append (interval68160.append interval68288)).append ((interval68416.append interval68544).append (interval68672.append interval68800)))

end Sic4.Anchor.Replay.GraphTrace
