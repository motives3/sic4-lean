import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 801089 through 802112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval801088 : Range fixed 801088 128 := verified_hot (by decide +kernel)
private theorem interval801216 : Range fixed 801216 128 := verified_hot (by decide +kernel)
private theorem interval801344 : Range fixed 801344 128 := verified_hot (by decide +kernel)
private theorem interval801472 : Range fixed 801472 128 := verified_hot (by decide +kernel)
private theorem interval801600 : Range fixed 801600 128 := verified_hot (by decide +kernel)
private theorem interval801728 : Range fixed 801728 128 := verified_hot (by decide +kernel)
private theorem interval801856 : Range fixed 801856 128 := verified_hot (by decide +kernel)
private theorem interval801984 : Range fixed 801984 128 := verified_hot (by decide +kernel)

theorem page780 : Range fixed 801088 1024 :=
  (((interval801088.append interval801216).append (interval801344.append interval801472)).append ((interval801600.append interval801728).append (interval801856.append interval801984)))

end Sic4.Anchor.Replay.GraphTrace
