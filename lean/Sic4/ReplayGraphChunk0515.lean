import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 529729 through 530752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval529728 : Range fixed 529728 128 := verified_hot (by decide +kernel)
private theorem interval529856 : Range fixed 529856 128 := verified_hot (by decide +kernel)
private theorem interval529984 : Range fixed 529984 128 := verified_hot (by decide +kernel)
private theorem interval530112 : Range fixed 530112 128 := verified_hot (by decide +kernel)
private theorem interval530240 : Range fixed 530240 128 := verified_hot (by decide +kernel)
private theorem interval530368 : Range fixed 530368 128 := verified_hot (by decide +kernel)
private theorem interval530496 : Range fixed 530496 128 := verified_hot (by decide +kernel)
private theorem interval530624 : Range fixed 530624 128 := verified_hot (by decide +kernel)

theorem page515 : Range fixed 529728 1024 :=
  (((interval529728.append interval529856).append (interval529984.append interval530112)).append ((interval530240.append interval530368).append (interval530496.append interval530624)))

end Sic4.Anchor.Replay.GraphTrace
