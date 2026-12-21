import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 703809 through 704832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval703808 : Range fixed 703808 128 := verified_hot (by decide +kernel)
private theorem interval703936 : Range fixed 703936 128 := verified_hot (by decide +kernel)
private theorem interval704064 : Range fixed 704064 128 := verified_hot (by decide +kernel)
private theorem interval704192 : Range fixed 704192 128 := verified_hot (by decide +kernel)
private theorem interval704320 : Range fixed 704320 128 := verified_hot (by decide +kernel)
private theorem interval704448 : Range fixed 704448 128 := verified_hot (by decide +kernel)
private theorem interval704576 : Range fixed 704576 128 := verified_hot (by decide +kernel)
private theorem interval704704 : Range fixed 704704 128 := verified_hot (by decide +kernel)

theorem page685 : Range fixed 703808 1024 :=
  (((interval703808.append interval703936).append (interval704064.append interval704192)).append ((interval704320.append interval704448).append (interval704576.append interval704704)))

end Sic4.Anchor.Replay.GraphTrace
