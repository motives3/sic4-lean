import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 256321 through 257344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval256320 : Range fixed 256320 128 := verified_hot (by decide +kernel)
private theorem interval256448 : Range fixed 256448 128 := verified_hot (by decide +kernel)
private theorem interval256576 : Range fixed 256576 128 := verified_hot (by decide +kernel)
private theorem interval256704 : Range fixed 256704 128 := verified_hot (by decide +kernel)
private theorem interval256832 : Range fixed 256832 128 := verified_hot (by decide +kernel)
private theorem interval256960 : Range fixed 256960 128 := verified_hot (by decide +kernel)
private theorem interval257088 : Range fixed 257088 128 := verified_hot (by decide +kernel)
private theorem interval257216 : Range fixed 257216 128 := verified_hot (by decide +kernel)

theorem page248 : Range fixed 256320 1024 :=
  (((interval256320.append interval256448).append (interval256576.append interval256704)).append ((interval256832.append interval256960).append (interval257088.append interval257216)))

end Sic4.Anchor.Replay.GraphTrace
