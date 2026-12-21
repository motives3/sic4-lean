import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 712001 through 713024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval712000 : Range fixed 712000 128 := verified_hot (by decide +kernel)
private theorem interval712128 : Range fixed 712128 128 := verified_hot (by decide +kernel)
private theorem interval712256 : Range fixed 712256 128 := verified_hot (by decide +kernel)
private theorem interval712384 : Range fixed 712384 128 := verified_hot (by decide +kernel)
private theorem interval712512 : Range fixed 712512 128 := verified_hot (by decide +kernel)
private theorem interval712640 : Range fixed 712640 128 := verified_hot (by decide +kernel)
private theorem interval712768 : Range fixed 712768 128 := verified_hot (by decide +kernel)
private theorem interval712896 : Range fixed 712896 128 := verified_hot (by decide +kernel)

theorem page693 : Range fixed 712000 1024 :=
  (((interval712000.append interval712128).append (interval712256.append interval712384)).append ((interval712512.append interval712640).append (interval712768.append interval712896)))

end Sic4.Anchor.Replay.GraphTrace
