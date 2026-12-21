import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 720193 through 721216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval720192 : Range fixed 720192 128 := verified_hot (by decide +kernel)
private theorem interval720320 : Range fixed 720320 128 := verified_hot (by decide +kernel)
private theorem interval720448 : Range fixed 720448 128 := verified_hot (by decide +kernel)
private theorem interval720576 : Range fixed 720576 128 := verified_hot (by decide +kernel)
private theorem interval720704 : Range fixed 720704 128 := verified_hot (by decide +kernel)
private theorem interval720832 : Range fixed 720832 128 := verified_hot (by decide +kernel)
private theorem interval720960 : Range fixed 720960 128 := verified_hot (by decide +kernel)
private theorem interval721088 : Range fixed 721088 128 := verified_hot (by decide +kernel)

theorem page701 : Range fixed 720192 1024 :=
  (((interval720192.append interval720320).append (interval720448.append interval720576)).append ((interval720704.append interval720832).append (interval720960.append interval721088)))

end Sic4.Anchor.Replay.GraphTrace
