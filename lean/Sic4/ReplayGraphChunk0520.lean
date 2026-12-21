import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 534849 through 535872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval534848 : Range fixed 534848 128 := verified_hot (by decide +kernel)
private theorem interval534976 : Range fixed 534976 128 := verified_hot (by decide +kernel)
private theorem interval535104 : Range fixed 535104 128 := verified_hot (by decide +kernel)
private theorem interval535232 : Range fixed 535232 128 := verified_hot (by decide +kernel)
private theorem interval535360 : Range fixed 535360 128 := verified_hot (by decide +kernel)
private theorem interval535488 : Range fixed 535488 128 := verified_hot (by decide +kernel)
private theorem interval535616 : Range fixed 535616 128 := verified_hot (by decide +kernel)
private theorem interval535744 : Range fixed 535744 128 := verified_hot (by decide +kernel)

theorem page520 : Range fixed 534848 1024 :=
  (((interval534848.append interval534976).append (interval535104.append interval535232)).append ((interval535360.append interval535488).append (interval535616.append interval535744)))

end Sic4.Anchor.Replay.GraphTrace
