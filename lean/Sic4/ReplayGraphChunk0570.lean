import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 586049 through 587072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval586048 : Range fixed 586048 128 := verified_hot (by decide +kernel)
private theorem interval586176 : Range fixed 586176 128 := verified_hot (by decide +kernel)
private theorem interval586304 : Range fixed 586304 128 := verified_hot (by decide +kernel)
private theorem interval586432 : Range fixed 586432 128 := verified_hot (by decide +kernel)
private theorem interval586560 : Range fixed 586560 128 := verified_hot (by decide +kernel)
private theorem interval586688 : Range fixed 586688 128 := verified_hot (by decide +kernel)
private theorem interval586816 : Range fixed 586816 128 := verified_hot (by decide +kernel)
private theorem interval586944 : Range fixed 586944 128 := verified_hot (by decide +kernel)

theorem page570 : Range fixed 586048 1024 :=
  (((interval586048.append interval586176).append (interval586304.append interval586432)).append ((interval586560.append interval586688).append (interval586816.append interval586944)))

end Sic4.Anchor.Replay.GraphTrace
