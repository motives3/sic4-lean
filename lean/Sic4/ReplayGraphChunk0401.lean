import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 412993 through 414016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval412992 : Range fixed 412992 128 := verified_hot (by decide +kernel)
private theorem interval413120 : Range fixed 413120 128 := verified_hot (by decide +kernel)
private theorem interval413248 : Range fixed 413248 128 := verified_hot (by decide +kernel)
private theorem interval413376 : Range fixed 413376 128 := verified_hot (by decide +kernel)
private theorem interval413504 : Range fixed 413504 128 := verified_hot (by decide +kernel)
private theorem interval413632 : Range fixed 413632 128 := verified_hot (by decide +kernel)
private theorem interval413760 : Range fixed 413760 128 := verified_hot (by decide +kernel)
private theorem interval413888 : Range fixed 413888 128 := verified_hot (by decide +kernel)

theorem page401 : Range fixed 412992 1024 :=
  (((interval412992.append interval413120).append (interval413248.append interval413376)).append ((interval413504.append interval413632).append (interval413760.append interval413888)))

end Sic4.Anchor.Replay.GraphTrace
