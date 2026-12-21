import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 656705 through 657728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval656704 : Range fixed 656704 128 := verified_hot (by decide +kernel)
private theorem interval656832 : Range fixed 656832 128 := verified_hot (by decide +kernel)
private theorem interval656960 : Range fixed 656960 128 := verified_hot (by decide +kernel)
private theorem interval657088 : Range fixed 657088 128 := verified_hot (by decide +kernel)
private theorem interval657216 : Range fixed 657216 128 := verified_hot (by decide +kernel)
private theorem interval657344 : Range fixed 657344 128 := verified_hot (by decide +kernel)
private theorem interval657472 : Range fixed 657472 128 := verified_hot (by decide +kernel)
private theorem interval657600 : Range fixed 657600 128 := verified_hot (by decide +kernel)

theorem page639 : Range fixed 656704 1024 :=
  (((interval656704.append interval656832).append (interval656960.append interval657088)).append ((interval657216.append interval657344).append (interval657472.append interval657600)))

end Sic4.Anchor.Replay.GraphTrace
