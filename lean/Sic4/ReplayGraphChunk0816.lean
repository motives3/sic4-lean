import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 837953 through 838976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval837952 : Range fixed 837952 128 := verified_hot (by decide +kernel)
private theorem interval838080 : Range fixed 838080 128 := verified_hot (by decide +kernel)
private theorem interval838208 : Range fixed 838208 128 := verified_hot (by decide +kernel)
private theorem interval838336 : Range fixed 838336 128 := verified_hot (by decide +kernel)
private theorem interval838464 : Range fixed 838464 128 := verified_hot (by decide +kernel)
private theorem interval838592 : Range fixed 838592 128 := verified_hot (by decide +kernel)
private theorem interval838720 : Range fixed 838720 128 := verified_hot (by decide +kernel)
private theorem interval838848 : Range fixed 838848 128 := verified_hot (by decide +kernel)

theorem page816 : Range fixed 837952 1024 :=
  (((interval837952.append interval838080).append (interval838208.append interval838336)).append ((interval838464.append interval838592).append (interval838720.append interval838848)))

end Sic4.Anchor.Replay.GraphTrace
