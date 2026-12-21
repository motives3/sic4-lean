import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 851265 through 852288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval851264 : Range fixed 851264 128 := verified_hot (by decide +kernel)
private theorem interval851392 : Range fixed 851392 128 := verified_hot (by decide +kernel)
private theorem interval851520 : Range fixed 851520 128 := verified_hot (by decide +kernel)
private theorem interval851648 : Range fixed 851648 128 := verified_hot (by decide +kernel)
private theorem interval851776 : Range fixed 851776 128 := verified_hot (by decide +kernel)
private theorem interval851904 : Range fixed 851904 128 := verified_hot (by decide +kernel)
private theorem interval852032 : Range fixed 852032 128 := verified_hot (by decide +kernel)
private theorem interval852160 : Range fixed 852160 128 := verified_hot (by decide +kernel)

theorem page829 : Range fixed 851264 1024 :=
  (((interval851264.append interval851392).append (interval851520.append interval851648)).append ((interval851776.append interval851904).append (interval852032.append interval852160)))

end Sic4.Anchor.Replay.GraphTrace
