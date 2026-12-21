import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 976193 through 977216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval976192 : Range fixed 976192 128 := verified_hot (by decide +kernel)
private theorem interval976320 : Range fixed 976320 128 := verified_hot (by decide +kernel)
private theorem interval976448 : Range fixed 976448 128 := verified_hot (by decide +kernel)
private theorem interval976576 : Range fixed 976576 128 := verified_hot (by decide +kernel)
private theorem interval976704 : Range fixed 976704 128 := verified_hot (by decide +kernel)
private theorem interval976832 : Range fixed 976832 128 := verified_hot (by decide +kernel)
private theorem interval976960 : Range fixed 976960 128 := verified_hot (by decide +kernel)
private theorem interval977088 : Range fixed 977088 128 := verified_hot (by decide +kernel)

theorem page951 : Range fixed 976192 1024 :=
  (((interval976192.append interval976320).append (interval976448.append interval976576)).append ((interval976704.append interval976832).append (interval976960.append interval977088)))

end Sic4.Anchor.Replay.GraphTrace
