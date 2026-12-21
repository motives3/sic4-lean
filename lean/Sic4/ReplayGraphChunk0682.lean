import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 700737 through 701760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval700736 : Range fixed 700736 128 := verified_hot (by decide +kernel)
private theorem interval700864 : Range fixed 700864 128 := verified_hot (by decide +kernel)
private theorem interval700992 : Range fixed 700992 128 := verified_hot (by decide +kernel)
private theorem interval701120 : Range fixed 701120 128 := verified_hot (by decide +kernel)
private theorem interval701248 : Range fixed 701248 128 := verified_hot (by decide +kernel)
private theorem interval701376 : Range fixed 701376 128 := verified_hot (by decide +kernel)
private theorem interval701504 : Range fixed 701504 128 := verified_hot (by decide +kernel)
private theorem interval701632 : Range fixed 701632 128 := verified_hot (by decide +kernel)

theorem page682 : Range fixed 700736 1024 :=
  (((interval700736.append interval700864).append (interval700992.append interval701120)).append ((interval701248.append interval701376).append (interval701504.append interval701632)))

end Sic4.Anchor.Replay.GraphTrace
