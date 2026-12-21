import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 968001 through 969024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval968000 : Range fixed 968000 128 := verified_hot (by decide +kernel)
private theorem interval968128 : Range fixed 968128 128 := verified_hot (by decide +kernel)
private theorem interval968256 : Range fixed 968256 128 := verified_hot (by decide +kernel)
private theorem interval968384 : Range fixed 968384 128 := verified_hot (by decide +kernel)
private theorem interval968512 : Range fixed 968512 128 := verified_hot (by decide +kernel)
private theorem interval968640 : Range fixed 968640 128 := verified_hot (by decide +kernel)
private theorem interval968768 : Range fixed 968768 128 := verified_hot (by decide +kernel)
private theorem interval968896 : Range fixed 968896 128 := verified_hot (by decide +kernel)

theorem page943 : Range fixed 968000 1024 :=
  (((interval968000.append interval968128).append (interval968256.append interval968384)).append ((interval968512.append interval968640).append (interval968768.append interval968896)))

end Sic4.Anchor.Replay.GraphTrace
