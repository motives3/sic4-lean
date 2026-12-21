import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 765249 through 766272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval765248 : Range fixed 765248 128 := verified_hot (by decide +kernel)
private theorem interval765376 : Range fixed 765376 128 := verified_hot (by decide +kernel)
private theorem interval765504 : Range fixed 765504 128 := verified_hot (by decide +kernel)
private theorem interval765632 : Range fixed 765632 128 := verified_hot (by decide +kernel)
private theorem interval765760 : Range fixed 765760 128 := verified_hot (by decide +kernel)
private theorem interval765888 : Range fixed 765888 128 := verified_hot (by decide +kernel)
private theorem interval766016 : Range fixed 766016 128 := verified_hot (by decide +kernel)
private theorem interval766144 : Range fixed 766144 128 := verified_hot (by decide +kernel)

theorem page745 : Range fixed 765248 1024 :=
  (((interval765248.append interval765376).append (interval765504.append interval765632)).append ((interval765760.append interval765888).append (interval766016.append interval766144)))

end Sic4.Anchor.Replay.GraphTrace
