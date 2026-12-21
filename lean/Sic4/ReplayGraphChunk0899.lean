import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 922945 through 923968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval922944 : Range fixed 922944 128 := verified_hot (by decide +kernel)
private theorem interval923072 : Range fixed 923072 128 := verified_hot (by decide +kernel)
private theorem interval923200 : Range fixed 923200 128 := verified_hot (by decide +kernel)
private theorem interval923328 : Range fixed 923328 128 := verified_hot (by decide +kernel)
private theorem interval923456 : Range fixed 923456 128 := verified_hot (by decide +kernel)
private theorem interval923584 : Range fixed 923584 128 := verified_hot (by decide +kernel)
private theorem interval923712 : Range fixed 923712 128 := verified_hot (by decide +kernel)
private theorem interval923840 : Range fixed 923840 128 := verified_hot (by decide +kernel)

theorem page899 : Range fixed 922944 1024 :=
  (((interval922944.append interval923072).append (interval923200.append interval923328)).append ((interval923456.append interval923584).append (interval923712.append interval923840)))

end Sic4.Anchor.Replay.GraphTrace
