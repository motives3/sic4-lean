import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 95553 through 96576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval95552 : Range fixed 95552 128 := verified_hot (by decide +kernel)
private theorem interval95680 : Range fixed 95680 128 := verified_hot (by decide +kernel)
private theorem interval95808 : Range fixed 95808 128 := verified_hot (by decide +kernel)
private theorem interval95936 : Range fixed 95936 128 := verified_hot (by decide +kernel)
private theorem interval96064 : Range fixed 96064 128 := verified_hot (by decide +kernel)
private theorem interval96192 : Range fixed 96192 128 := verified_hot (by decide +kernel)
private theorem interval96320 : Range fixed 96320 128 := verified_hot (by decide +kernel)
private theorem interval96448 : Range fixed 96448 128 := verified_hot (by decide +kernel)

theorem page91 : Range fixed 95552 1024 :=
  (((interval95552.append interval95680).append (interval95808.append interval95936)).append ((interval96064.append interval96192).append (interval96320.append interval96448)))

end Sic4.Anchor.Replay.GraphTrace
