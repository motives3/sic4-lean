import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 216385 through 217408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval216384 : Range fixed 216384 128 := verified_hot (by decide +kernel)
private theorem interval216512 : Range fixed 216512 128 := verified_hot (by decide +kernel)
private theorem interval216640 : Range fixed 216640 128 := verified_hot (by decide +kernel)
private theorem interval216768 : Range fixed 216768 128 := verified_hot (by decide +kernel)
private theorem interval216896 : Range fixed 216896 128 := verified_hot (by decide +kernel)
private theorem interval217024 : Range fixed 217024 128 := verified_hot (by decide +kernel)
private theorem interval217152 : Range fixed 217152 128 := verified_hot (by decide +kernel)
private theorem interval217280 : Range fixed 217280 128 := verified_hot (by decide +kernel)

theorem page209 : Range fixed 216384 1024 :=
  (((interval216384.append interval216512).append (interval216640.append interval216768)).append ((interval216896.append interval217024).append (interval217152.append interval217280)))

end Sic4.Anchor.Replay.GraphTrace
