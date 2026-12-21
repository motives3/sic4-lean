import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 224577 through 225600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval224576 : Range fixed 224576 128 := verified_hot (by decide +kernel)
private theorem interval224704 : Range fixed 224704 128 := verified_hot (by decide +kernel)
private theorem interval224832 : Range fixed 224832 128 := verified_hot (by decide +kernel)
private theorem interval224960 : Range fixed 224960 128 := verified_hot (by decide +kernel)
private theorem interval225088 : Range fixed 225088 128 := verified_hot (by decide +kernel)
private theorem interval225216 : Range fixed 225216 128 := verified_hot (by decide +kernel)
private theorem interval225344 : Range fixed 225344 128 := verified_hot (by decide +kernel)
private theorem interval225472 : Range fixed 225472 128 := verified_hot (by decide +kernel)

theorem page217 : Range fixed 224576 1024 :=
  (((interval224576.append interval224704).append (interval224832.append interval224960)).append ((interval225088.append interval225216).append (interval225344.append interval225472)))

end Sic4.Anchor.Replay.GraphTrace
