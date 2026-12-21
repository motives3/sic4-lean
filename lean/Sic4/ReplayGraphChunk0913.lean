import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 937281 through 938304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval937280 : Range fixed 937280 128 := verified_hot (by decide +kernel)
private theorem interval937408 : Range fixed 937408 128 := verified_hot (by decide +kernel)
private theorem interval937536 : Range fixed 937536 128 := verified_hot (by decide +kernel)
private theorem interval937664 : Range fixed 937664 128 := verified_hot (by decide +kernel)
private theorem interval937792 : Range fixed 937792 128 := verified_hot (by decide +kernel)
private theorem interval937920 : Range fixed 937920 128 := verified_hot (by decide +kernel)
private theorem interval938048 : Range fixed 938048 128 := verified_hot (by decide +kernel)
private theorem interval938176 : Range fixed 938176 128 := verified_hot (by decide +kernel)

theorem page913 : Range fixed 937280 1024 :=
  (((interval937280.append interval937408).append (interval937536.append interval937664)).append ((interval937792.append interval937920).append (interval938048.append interval938176)))

end Sic4.Anchor.Replay.GraphTrace
