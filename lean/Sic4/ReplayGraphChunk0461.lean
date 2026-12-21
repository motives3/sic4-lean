import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 474433 through 475456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval474432 : Range fixed 474432 128 := verified_hot (by decide +kernel)
private theorem interval474560 : Range fixed 474560 128 := verified_hot (by decide +kernel)
private theorem interval474688 : Range fixed 474688 128 := verified_hot (by decide +kernel)
private theorem interval474816 : Range fixed 474816 128 := verified_hot (by decide +kernel)
private theorem interval474944 : Range fixed 474944 128 := verified_hot (by decide +kernel)
private theorem interval475072 : Range fixed 475072 128 := verified_hot (by decide +kernel)
private theorem interval475200 : Range fixed 475200 128 := verified_hot (by decide +kernel)
private theorem interval475328 : Range fixed 475328 128 := verified_hot (by decide +kernel)

theorem page461 : Range fixed 474432 1024 :=
  (((interval474432.append interval474560).append (interval474688.append interval474816)).append ((interval474944.append interval475072).append (interval475200.append interval475328)))

end Sic4.Anchor.Replay.GraphTrace
