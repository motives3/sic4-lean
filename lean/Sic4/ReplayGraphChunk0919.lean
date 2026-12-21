import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 943425 through 944448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval943424 : Range fixed 943424 128 := verified_hot (by decide +kernel)
private theorem interval943552 : Range fixed 943552 128 := verified_hot (by decide +kernel)
private theorem interval943680 : Range fixed 943680 128 := verified_hot (by decide +kernel)
private theorem interval943808 : Range fixed 943808 128 := verified_hot (by decide +kernel)
private theorem interval943936 : Range fixed 943936 128 := verified_hot (by decide +kernel)
private theorem interval944064 : Range fixed 944064 128 := verified_hot (by decide +kernel)
private theorem interval944192 : Range fixed 944192 128 := verified_hot (by decide +kernel)
private theorem interval944320 : Range fixed 944320 128 := verified_hot (by decide +kernel)

theorem page919 : Range fixed 943424 1024 :=
  (((interval943424.append interval943552).append (interval943680.append interval943808)).append ((interval943936.append interval944064).append (interval944192.append interval944320)))

end Sic4.Anchor.Replay.GraphTrace
