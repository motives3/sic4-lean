import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 796993 through 798016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval796992 : Range fixed 796992 128 := verified_hot (by decide +kernel)
private theorem interval797120 : Range fixed 797120 128 := verified_hot (by decide +kernel)
private theorem interval797248 : Range fixed 797248 128 := verified_hot (by decide +kernel)
private theorem interval797376 : Range fixed 797376 128 := verified_hot (by decide +kernel)
private theorem interval797504 : Range fixed 797504 128 := verified_hot (by decide +kernel)
private theorem interval797632 : Range fixed 797632 128 := verified_hot (by decide +kernel)
private theorem interval797760 : Range fixed 797760 128 := verified_hot (by decide +kernel)
private theorem interval797888 : Range fixed 797888 128 := verified_hot (by decide +kernel)

theorem page776 : Range fixed 796992 1024 :=
  (((interval796992.append interval797120).append (interval797248.append interval797376)).append ((interval797504.append interval797632).append (interval797760.append interval797888)))

end Sic4.Anchor.Replay.GraphTrace
