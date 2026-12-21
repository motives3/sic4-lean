import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 577857 through 578880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval577856 : Range fixed 577856 128 := verified_hot (by decide +kernel)
private theorem interval577984 : Range fixed 577984 128 := verified_hot (by decide +kernel)
private theorem interval578112 : Range fixed 578112 128 := verified_hot (by decide +kernel)
private theorem interval578240 : Range fixed 578240 128 := verified_hot (by decide +kernel)
private theorem interval578368 : Range fixed 578368 128 := verified_hot (by decide +kernel)
private theorem interval578496 : Range fixed 578496 128 := verified_hot (by decide +kernel)
private theorem interval578624 : Range fixed 578624 128 := verified_hot (by decide +kernel)
private theorem interval578752 : Range fixed 578752 128 := verified_hot (by decide +kernel)

theorem page562 : Range fixed 577856 1024 :=
  (((interval577856.append interval577984).append (interval578112.append interval578240)).append ((interval578368.append interval578496).append (interval578624.append interval578752)))

end Sic4.Anchor.Replay.GraphTrace
