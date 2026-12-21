import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 811329 through 812352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval811328 : Range fixed 811328 128 := verified_hot (by decide +kernel)
private theorem interval811456 : Range fixed 811456 128 := verified_hot (by decide +kernel)
private theorem interval811584 : Range fixed 811584 128 := verified_hot (by decide +kernel)
private theorem interval811712 : Range fixed 811712 128 := verified_hot (by decide +kernel)
private theorem interval811840 : Range fixed 811840 128 := verified_hot (by decide +kernel)
private theorem interval811968 : Range fixed 811968 128 := verified_hot (by decide +kernel)
private theorem interval812096 : Range fixed 812096 128 := verified_hot (by decide +kernel)
private theorem interval812224 : Range fixed 812224 128 := verified_hot (by decide +kernel)

theorem page790 : Range fixed 811328 1024 :=
  (((interval811328.append interval811456).append (interval811584.append interval811712)).append ((interval811840.append interval811968).append (interval812096.append interval812224)))

end Sic4.Anchor.Replay.GraphTrace
