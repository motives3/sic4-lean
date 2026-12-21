import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 374081 through 375104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval374080 : Range fixed 374080 128 := verified_hot (by decide +kernel)
private theorem interval374208 : Range fixed 374208 128 := verified_hot (by decide +kernel)
private theorem interval374336 : Range fixed 374336 128 := verified_hot (by decide +kernel)
private theorem interval374464 : Range fixed 374464 128 := verified_hot (by decide +kernel)
private theorem interval374592 : Range fixed 374592 128 := verified_hot (by decide +kernel)
private theorem interval374720 : Range fixed 374720 128 := verified_hot (by decide +kernel)
private theorem interval374848 : Range fixed 374848 128 := verified_hot (by decide +kernel)
private theorem interval374976 : Range fixed 374976 128 := verified_hot (by decide +kernel)

theorem page363 : Range fixed 374080 1024 :=
  (((interval374080.append interval374208).append (interval374336.append interval374464)).append ((interval374592.append interval374720).append (interval374848.append interval374976)))

end Sic4.Anchor.Replay.GraphTrace
