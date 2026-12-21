import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 278849 through 279872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval278848 : Range fixed 278848 128 := verified_hot (by decide +kernel)
private theorem interval278976 : Range fixed 278976 128 := verified_hot (by decide +kernel)
private theorem interval279104 : Range fixed 279104 128 := verified_hot (by decide +kernel)
private theorem interval279232 : Range fixed 279232 128 := verified_hot (by decide +kernel)
private theorem interval279360 : Range fixed 279360 128 := verified_hot (by decide +kernel)
private theorem interval279488 : Range fixed 279488 128 := verified_hot (by decide +kernel)
private theorem interval279616 : Range fixed 279616 128 := verified_hot (by decide +kernel)
private theorem interval279744 : Range fixed 279744 128 := verified_hot (by decide +kernel)

theorem page270 : Range fixed 278848 1024 :=
  (((interval278848.append interval278976).append (interval279104.append interval279232)).append ((interval279360.append interval279488).append (interval279616.append interval279744)))

end Sic4.Anchor.Replay.GraphTrace
