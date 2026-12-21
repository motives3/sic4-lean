import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1085761 through 1086784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1085760 : Range fixed 1085760 128 := verified_hot (by decide +kernel)
private theorem interval1085888 : Range fixed 1085888 128 := verified_hot (by decide +kernel)
private theorem interval1086016 : Range fixed 1086016 128 := verified_hot (by decide +kernel)
private theorem interval1086144 : Range fixed 1086144 128 := verified_hot (by decide +kernel)
private theorem interval1086272 : Range fixed 1086272 128 := verified_hot (by decide +kernel)
private theorem interval1086400 : Range fixed 1086400 128 := verified_hot (by decide +kernel)
private theorem interval1086528 : Range fixed 1086528 128 := verified_hot (by decide +kernel)
private theorem interval1086656 : Range fixed 1086656 128 := verified_hot (by decide +kernel)

theorem page1058 : Range fixed 1085760 1024 :=
  (((interval1085760.append interval1085888).append (interval1086016.append interval1086144)).append ((interval1086272.append interval1086400).append (interval1086528.append interval1086656)))

end Sic4.Anchor.Replay.GraphTrace
