import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 128321 through 129344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval128320 : Range fixed 128320 128 := verified_hot (by decide +kernel)
private theorem interval128448 : Range fixed 128448 128 := verified_hot (by decide +kernel)
private theorem interval128576 : Range fixed 128576 128 := verified_hot (by decide +kernel)
private theorem interval128704 : Range fixed 128704 128 := verified_hot (by decide +kernel)
private theorem interval128832 : Range fixed 128832 128 := verified_hot (by decide +kernel)
private theorem interval128960 : Range fixed 128960 128 := verified_hot (by decide +kernel)
private theorem interval129088 : Range fixed 129088 128 := verified_hot (by decide +kernel)
private theorem interval129216 : Range fixed 129216 128 := verified_hot (by decide +kernel)

theorem page123 : Range fixed 128320 1024 :=
  (((interval128320.append interval128448).append (interval128576.append interval128704)).append ((interval128832.append interval128960).append (interval129088.append interval129216)))

end Sic4.Anchor.Replay.GraphTrace
