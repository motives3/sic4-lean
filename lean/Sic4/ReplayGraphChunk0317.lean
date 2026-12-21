import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 326977 through 328000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval326976 : Range fixed 326976 128 := verified_hot (by decide +kernel)
private theorem interval327104 : Range fixed 327104 128 := verified_hot (by decide +kernel)
private theorem interval327232 : Range fixed 327232 128 := verified_hot (by decide +kernel)
private theorem interval327360 : Range fixed 327360 128 := verified_hot (by decide +kernel)
private theorem interval327488 : Range fixed 327488 128 := verified_hot (by decide +kernel)
private theorem interval327616 : Range fixed 327616 128 := verified_hot (by decide +kernel)
private theorem interval327744 : Range fixed 327744 128 := verified_hot (by decide +kernel)
private theorem interval327872 : Range fixed 327872 128 := verified_hot (by decide +kernel)

theorem page317 : Range fixed 326976 1024 :=
  (((interval326976.append interval327104).append (interval327232.append interval327360)).append ((interval327488.append interval327616).append (interval327744.append interval327872)))

end Sic4.Anchor.Replay.GraphTrace
