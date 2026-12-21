import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 790849 through 791872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval790848 : Range fixed 790848 128 := verified_hot (by decide +kernel)
private theorem interval790976 : Range fixed 790976 128 := verified_hot (by decide +kernel)
private theorem interval791104 : Range fixed 791104 128 := verified_hot (by decide +kernel)
private theorem interval791232 : Range fixed 791232 128 := verified_hot (by decide +kernel)
private theorem interval791360 : Range fixed 791360 128 := verified_hot (by decide +kernel)
private theorem interval791488 : Range fixed 791488 128 := verified_hot (by decide +kernel)
private theorem interval791616 : Range fixed 791616 128 := verified_hot (by decide +kernel)
private theorem interval791744 : Range fixed 791744 128 := verified_hot (by decide +kernel)

theorem page770 : Range fixed 790848 1024 :=
  (((interval790848.append interval790976).append (interval791104.append interval791232)).append ((interval791360.append interval791488).append (interval791616.append interval791744)))

end Sic4.Anchor.Replay.GraphTrace
