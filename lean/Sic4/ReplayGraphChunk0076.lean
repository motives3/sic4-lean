import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 80193 through 81216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval80192 : Range fixed 80192 128 := verified_hot (by decide +kernel)
private theorem interval80320 : Range fixed 80320 128 := verified_hot (by decide +kernel)
private theorem interval80448 : Range fixed 80448 128 := verified_hot (by decide +kernel)
private theorem interval80576 : Range fixed 80576 128 := verified_hot (by decide +kernel)
private theorem interval80704 : Range fixed 80704 128 := verified_hot (by decide +kernel)
private theorem interval80832 : Range fixed 80832 128 := verified_hot (by decide +kernel)
private theorem interval80960 : Range fixed 80960 128 := verified_hot (by decide +kernel)
private theorem interval81088 : Range fixed 81088 128 := verified_hot (by decide +kernel)

theorem page76 : Range fixed 80192 1024 :=
  (((interval80192.append interval80320).append (interval80448.append interval80576)).append ((interval80704.append interval80832).append (interval80960.append interval81088)))

end Sic4.Anchor.Replay.GraphTrace
