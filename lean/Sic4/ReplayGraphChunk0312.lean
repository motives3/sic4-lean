import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 321857 through 322880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval321856 : Range fixed 321856 128 := verified_hot (by decide +kernel)
private theorem interval321984 : Range fixed 321984 128 := verified_hot (by decide +kernel)
private theorem interval322112 : Range fixed 322112 128 := verified_hot (by decide +kernel)
private theorem interval322240 : Range fixed 322240 128 := verified_hot (by decide +kernel)
private theorem interval322368 : Range fixed 322368 128 := verified_hot (by decide +kernel)
private theorem interval322496 : Range fixed 322496 128 := verified_hot (by decide +kernel)
private theorem interval322624 : Range fixed 322624 128 := verified_hot (by decide +kernel)
private theorem interval322752 : Range fixed 322752 128 := verified_hot (by decide +kernel)

theorem page312 : Range fixed 321856 1024 :=
  (((interval321856.append interval321984).append (interval322112.append interval322240)).append ((interval322368.append interval322496).append (interval322624.append interval322752)))

end Sic4.Anchor.Replay.GraphTrace
