import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 747841 through 748864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval747840 : Range fixed 747840 128 := verified_hot (by decide +kernel)
private theorem interval747968 : Range fixed 747968 128 := verified_hot (by decide +kernel)
private theorem interval748096 : Range fixed 748096 128 := verified_hot (by decide +kernel)
private theorem interval748224 : Range fixed 748224 128 := verified_hot (by decide +kernel)
private theorem interval748352 : Range fixed 748352 128 := verified_hot (by decide +kernel)
private theorem interval748480 : Range fixed 748480 128 := verified_hot (by decide +kernel)
private theorem interval748608 : Range fixed 748608 128 := verified_hot (by decide +kernel)
private theorem interval748736 : Range fixed 748736 128 := verified_hot (by decide +kernel)

theorem page728 : Range fixed 747840 1024 :=
  (((interval747840.append interval747968).append (interval748096.append interval748224)).append ((interval748352.append interval748480).append (interval748608.append interval748736)))

end Sic4.Anchor.Replay.GraphTrace
