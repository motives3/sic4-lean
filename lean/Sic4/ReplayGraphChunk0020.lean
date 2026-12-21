import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 22849 through 23872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval22848 : Range fixed 22848 128 := verified_hot (by decide +kernel)
private theorem interval22976 : Range fixed 22976 128 := verified_hot (by decide +kernel)
private theorem interval23104 : Range fixed 23104 128 := verified_hot (by decide +kernel)
private theorem interval23232 : Range fixed 23232 128 := verified_hot (by decide +kernel)
private theorem interval23360 : Range fixed 23360 128 := verified_hot (by decide +kernel)
private theorem interval23488 : Range fixed 23488 128 := verified_hot (by decide +kernel)
private theorem interval23616 : Range fixed 23616 128 := verified_hot (by decide +kernel)
private theorem interval23744 : Range fixed 23744 128 := verified_hot (by decide +kernel)

theorem page20 : Range fixed 22848 1024 :=
  (((interval22848.append interval22976).append (interval23104.append interval23232)).append ((interval23360.append interval23488).append (interval23616.append interval23744)))

end Sic4.Anchor.Replay.GraphTrace
