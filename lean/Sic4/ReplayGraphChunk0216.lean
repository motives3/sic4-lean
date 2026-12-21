import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 223553 through 224576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval223552 : Range fixed 223552 128 := verified_hot (by decide +kernel)
private theorem interval223680 : Range fixed 223680 128 := verified_hot (by decide +kernel)
private theorem interval223808 : Range fixed 223808 128 := verified_hot (by decide +kernel)
private theorem interval223936 : Range fixed 223936 128 := verified_hot (by decide +kernel)
private theorem interval224064 : Range fixed 224064 128 := verified_hot (by decide +kernel)
private theorem interval224192 : Range fixed 224192 128 := verified_hot (by decide +kernel)
private theorem interval224320 : Range fixed 224320 128 := verified_hot (by decide +kernel)
private theorem interval224448 : Range fixed 224448 128 := verified_hot (by decide +kernel)

theorem page216 : Range fixed 223552 1024 :=
  (((interval223552.append interval223680).append (interval223808.append interval223936)).append ((interval224064.append interval224192).append (interval224320.append interval224448)))

end Sic4.Anchor.Replay.GraphTrace
