import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 150849 through 151872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval150848 : Range fixed 150848 128 := verified_hot (by decide +kernel)
private theorem interval150976 : Range fixed 150976 128 := verified_hot (by decide +kernel)
private theorem interval151104 : Range fixed 151104 128 := verified_hot (by decide +kernel)
private theorem interval151232 : Range fixed 151232 128 := verified_hot (by decide +kernel)
private theorem interval151360 : Range fixed 151360 128 := verified_hot (by decide +kernel)
private theorem interval151488 : Range fixed 151488 128 := verified_hot (by decide +kernel)
private theorem interval151616 : Range fixed 151616 128 := verified_hot (by decide +kernel)
private theorem interval151744 : Range fixed 151744 128 := verified_hot (by decide +kernel)

theorem page145 : Range fixed 150848 1024 :=
  (((interval150848.append interval150976).append (interval151104.append interval151232)).append ((interval151360.append interval151488).append (interval151616.append interval151744)))

end Sic4.Anchor.Replay.GraphTrace
