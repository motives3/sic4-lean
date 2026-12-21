import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 648513 through 649536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval648512 : Range fixed 648512 128 := verified_hot (by decide +kernel)
private theorem interval648640 : Range fixed 648640 128 := verified_hot (by decide +kernel)
private theorem interval648768 : Range fixed 648768 128 := verified_hot (by decide +kernel)
private theorem interval648896 : Range fixed 648896 128 := verified_hot (by decide +kernel)
private theorem interval649024 : Range fixed 649024 128 := verified_hot (by decide +kernel)
private theorem interval649152 : Range fixed 649152 128 := verified_hot (by decide +kernel)
private theorem interval649280 : Range fixed 649280 128 := verified_hot (by decide +kernel)
private theorem interval649408 : Range fixed 649408 128 := verified_hot (by decide +kernel)

theorem page631 : Range fixed 648512 1024 :=
  (((interval648512.append interval648640).append (interval648768.append interval648896)).append ((interval649024.append interval649152).append (interval649280.append interval649408)))

end Sic4.Anchor.Replay.GraphTrace
