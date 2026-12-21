import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 607553 through 608576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval607552 : Range fixed 607552 128 := verified_hot (by decide +kernel)
private theorem interval607680 : Range fixed 607680 128 := verified_hot (by decide +kernel)
private theorem interval607808 : Range fixed 607808 128 := verified_hot (by decide +kernel)
private theorem interval607936 : Range fixed 607936 128 := verified_hot (by decide +kernel)
private theorem interval608064 : Range fixed 608064 128 := verified_hot (by decide +kernel)
private theorem interval608192 : Range fixed 608192 128 := verified_hot (by decide +kernel)
private theorem interval608320 : Range fixed 608320 128 := verified_hot (by decide +kernel)
private theorem interval608448 : Range fixed 608448 128 := verified_hot (by decide +kernel)

theorem page591 : Range fixed 607552 1024 :=
  (((interval607552.append interval607680).append (interval607808.append interval607936)).append ((interval608064.append interval608192).append (interval608320.append interval608448)))

end Sic4.Anchor.Replay.GraphTrace
