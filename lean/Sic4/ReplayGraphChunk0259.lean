import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 267585 through 268608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval267584 : Range fixed 267584 128 := verified_hot (by decide +kernel)
private theorem interval267712 : Range fixed 267712 128 := verified_hot (by decide +kernel)
private theorem interval267840 : Range fixed 267840 128 := verified_hot (by decide +kernel)
private theorem interval267968 : Range fixed 267968 128 := verified_hot (by decide +kernel)
private theorem interval268096 : Range fixed 268096 128 := verified_hot (by decide +kernel)
private theorem interval268224 : Range fixed 268224 128 := verified_hot (by decide +kernel)
private theorem interval268352 : Range fixed 268352 128 := verified_hot (by decide +kernel)
private theorem interval268480 : Range fixed 268480 128 := verified_hot (by decide +kernel)

theorem page259 : Range fixed 267584 1024 :=
  (((interval267584.append interval267712).append (interval267840.append interval267968)).append ((interval268096.append interval268224).append (interval268352.append interval268480)))

end Sic4.Anchor.Replay.GraphTrace
