import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 401729 through 402752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval401728 : Range fixed 401728 128 := verified_hot (by decide +kernel)
private theorem interval401856 : Range fixed 401856 128 := verified_hot (by decide +kernel)
private theorem interval401984 : Range fixed 401984 128 := verified_hot (by decide +kernel)
private theorem interval402112 : Range fixed 402112 128 := verified_hot (by decide +kernel)
private theorem interval402240 : Range fixed 402240 128 := verified_hot (by decide +kernel)
private theorem interval402368 : Range fixed 402368 128 := verified_hot (by decide +kernel)
private theorem interval402496 : Range fixed 402496 128 := verified_hot (by decide +kernel)
private theorem interval402624 : Range fixed 402624 128 := verified_hot (by decide +kernel)

theorem page390 : Range fixed 401728 1024 :=
  (((interval401728.append interval401856).append (interval401984.append interval402112)).append ((interval402240.append interval402368).append (interval402496.append interval402624)))

end Sic4.Anchor.Replay.GraphTrace
