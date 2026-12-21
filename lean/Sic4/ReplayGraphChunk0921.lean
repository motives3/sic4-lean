import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 945473 through 946496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval945472 : Range fixed 945472 128 := verified_hot (by decide +kernel)
private theorem interval945600 : Range fixed 945600 128 := verified_hot (by decide +kernel)
private theorem interval945728 : Range fixed 945728 128 := verified_hot (by decide +kernel)
private theorem interval945856 : Range fixed 945856 128 := verified_hot (by decide +kernel)
private theorem interval945984 : Range fixed 945984 128 := verified_hot (by decide +kernel)
private theorem interval946112 : Range fixed 946112 128 := verified_hot (by decide +kernel)
private theorem interval946240 : Range fixed 946240 128 := verified_hot (by decide +kernel)
private theorem interval946368 : Range fixed 946368 128 := verified_hot (by decide +kernel)

theorem page921 : Range fixed 945472 1024 :=
  (((interval945472.append interval945600).append (interval945728.append interval945856)).append ((interval945984.append interval946112).append (interval946240.append interval946368)))

end Sic4.Anchor.Replay.GraphTrace
