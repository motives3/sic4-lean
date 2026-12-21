import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 479553 through 480576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval479552 : Range fixed 479552 128 := verified_hot (by decide +kernel)
private theorem interval479680 : Range fixed 479680 128 := verified_hot (by decide +kernel)
private theorem interval479808 : Range fixed 479808 128 := verified_hot (by decide +kernel)
private theorem interval479936 : Range fixed 479936 128 := verified_hot (by decide +kernel)
private theorem interval480064 : Range fixed 480064 128 := verified_hot (by decide +kernel)
private theorem interval480192 : Range fixed 480192 128 := verified_hot (by decide +kernel)
private theorem interval480320 : Range fixed 480320 128 := verified_hot (by decide +kernel)
private theorem interval480448 : Range fixed 480448 128 := verified_hot (by decide +kernel)

theorem page466 : Range fixed 479552 1024 :=
  (((interval479552.append interval479680).append (interval479808.append interval479936)).append ((interval480064.append interval480192).append (interval480320.append interval480448)))

end Sic4.Anchor.Replay.GraphTrace
