import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 795969 through 796992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval795968 : Range fixed 795968 128 := verified_hot (by decide +kernel)
private theorem interval796096 : Range fixed 796096 128 := verified_hot (by decide +kernel)
private theorem interval796224 : Range fixed 796224 128 := verified_hot (by decide +kernel)
private theorem interval796352 : Range fixed 796352 128 := verified_hot (by decide +kernel)
private theorem interval796480 : Range fixed 796480 128 := verified_hot (by decide +kernel)
private theorem interval796608 : Range fixed 796608 128 := verified_hot (by decide +kernel)
private theorem interval796736 : Range fixed 796736 128 := verified_hot (by decide +kernel)
private theorem interval796864 : Range fixed 796864 128 := verified_hot (by decide +kernel)

theorem page775 : Range fixed 795968 1024 :=
  (((interval795968.append interval796096).append (interval796224.append interval796352)).append ((interval796480.append interval796608).append (interval796736.append interval796864)))

end Sic4.Anchor.Replay.GraphTrace
