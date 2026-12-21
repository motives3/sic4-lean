import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 879937 through 880960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval879936 : Range fixed 879936 128 := verified_hot (by decide +kernel)
private theorem interval880064 : Range fixed 880064 128 := verified_hot (by decide +kernel)
private theorem interval880192 : Range fixed 880192 128 := verified_hot (by decide +kernel)
private theorem interval880320 : Range fixed 880320 128 := verified_hot (by decide +kernel)
private theorem interval880448 : Range fixed 880448 128 := verified_hot (by decide +kernel)
private theorem interval880576 : Range fixed 880576 128 := verified_hot (by decide +kernel)
private theorem interval880704 : Range fixed 880704 128 := verified_hot (by decide +kernel)
private theorem interval880832 : Range fixed 880832 128 := verified_hot (by decide +kernel)

theorem page857 : Range fixed 879936 1024 :=
  (((interval879936.append interval880064).append (interval880192.append interval880320)).append ((interval880448.append interval880576).append (interval880704.append interval880832)))

end Sic4.Anchor.Replay.GraphTrace
