import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 81217 through 82240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval81216 : Range fixed 81216 128 := verified_hot (by decide +kernel)
private theorem interval81344 : Range fixed 81344 128 := verified_hot (by decide +kernel)
private theorem interval81472 : Range fixed 81472 128 := verified_hot (by decide +kernel)
private theorem interval81600 : Range fixed 81600 128 := verified_hot (by decide +kernel)
private theorem interval81728 : Range fixed 81728 128 := verified_hot (by decide +kernel)
private theorem interval81856 : Range fixed 81856 128 := verified_hot (by decide +kernel)
private theorem interval81984 : Range fixed 81984 128 := verified_hot (by decide +kernel)
private theorem interval82112 : Range fixed 82112 128 := verified_hot (by decide +kernel)

theorem page77 : Range fixed 81216 1024 :=
  (((interval81216.append interval81344).append (interval81472.append interval81600)).append ((interval81728.append interval81856).append (interval81984.append interval82112)))

end Sic4.Anchor.Replay.GraphTrace
