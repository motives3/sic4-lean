import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 751937 through 752960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval751936 : Range fixed 751936 128 := verified_hot (by decide +kernel)
private theorem interval752064 : Range fixed 752064 128 := verified_hot (by decide +kernel)
private theorem interval752192 : Range fixed 752192 128 := verified_hot (by decide +kernel)
private theorem interval752320 : Range fixed 752320 128 := verified_hot (by decide +kernel)
private theorem interval752448 : Range fixed 752448 128 := verified_hot (by decide +kernel)
private theorem interval752576 : Range fixed 752576 128 := verified_hot (by decide +kernel)
private theorem interval752704 : Range fixed 752704 128 := verified_hot (by decide +kernel)
private theorem interval752832 : Range fixed 752832 128 := verified_hot (by decide +kernel)

theorem page732 : Range fixed 751936 1024 :=
  (((interval751936.append interval752064).append (interval752192.append interval752320)).append ((interval752448.append interval752576).append (interval752704.append interval752832)))

end Sic4.Anchor.Replay.GraphTrace
