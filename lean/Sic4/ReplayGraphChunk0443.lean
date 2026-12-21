import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 456001 through 457024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval456000 : Range fixed 456000 128 := verified_hot (by decide +kernel)
private theorem interval456128 : Range fixed 456128 128 := verified_hot (by decide +kernel)
private theorem interval456256 : Range fixed 456256 128 := verified_hot (by decide +kernel)
private theorem interval456384 : Range fixed 456384 128 := verified_hot (by decide +kernel)
private theorem interval456512 : Range fixed 456512 128 := verified_hot (by decide +kernel)
private theorem interval456640 : Range fixed 456640 128 := verified_hot (by decide +kernel)
private theorem interval456768 : Range fixed 456768 128 := verified_hot (by decide +kernel)
private theorem interval456896 : Range fixed 456896 128 := verified_hot (by decide +kernel)

theorem page443 : Range fixed 456000 1024 :=
  (((interval456000.append interval456128).append (interval456256.append interval456384)).append ((interval456512.append interval456640).append (interval456768.append interval456896)))

end Sic4.Anchor.Replay.GraphTrace
