import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1046849 through 1047872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1046848 : Range fixed 1046848 128 := verified_hot (by decide +kernel)
private theorem interval1046976 : Range fixed 1046976 128 := verified_hot (by decide +kernel)
private theorem interval1047104 : Range fixed 1047104 128 := verified_hot (by decide +kernel)
private theorem interval1047232 : Range fixed 1047232 128 := verified_hot (by decide +kernel)
private theorem interval1047360 : Range fixed 1047360 128 := verified_hot (by decide +kernel)
private theorem interval1047488 : Range fixed 1047488 128 := verified_hot (by decide +kernel)
private theorem interval1047616 : Range fixed 1047616 128 := verified_hot (by decide +kernel)
private theorem interval1047744 : Range fixed 1047744 128 := verified_hot (by decide +kernel)

theorem page1020 : Range fixed 1046848 1024 :=
  (((interval1046848.append interval1046976).append (interval1047104.append interval1047232)).append ((interval1047360.append interval1047488).append (interval1047616.append interval1047744)))

end Sic4.Anchor.Replay.GraphTrace
