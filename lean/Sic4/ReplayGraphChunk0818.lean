import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 840001 through 841024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval840000 : Range fixed 840000 128 := verified_hot (by decide +kernel)
private theorem interval840128 : Range fixed 840128 128 := verified_hot (by decide +kernel)
private theorem interval840256 : Range fixed 840256 128 := verified_hot (by decide +kernel)
private theorem interval840384 : Range fixed 840384 128 := verified_hot (by decide +kernel)
private theorem interval840512 : Range fixed 840512 128 := verified_hot (by decide +kernel)
private theorem interval840640 : Range fixed 840640 128 := verified_hot (by decide +kernel)
private theorem interval840768 : Range fixed 840768 128 := verified_hot (by decide +kernel)
private theorem interval840896 : Range fixed 840896 128 := verified_hot (by decide +kernel)

theorem page818 : Range fixed 840000 1024 :=
  (((interval840000.append interval840128).append (interval840256.append interval840384)).append ((interval840512.append interval840640).append (interval840768.append interval840896)))

end Sic4.Anchor.Replay.GraphTrace
