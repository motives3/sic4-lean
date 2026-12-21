import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 197953 through 198976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval197952 : Range fixed 197952 128 := verified_hot (by decide +kernel)
private theorem interval198080 : Range fixed 198080 128 := verified_hot (by decide +kernel)
private theorem interval198208 : Range fixed 198208 128 := verified_hot (by decide +kernel)
private theorem interval198336 : Range fixed 198336 128 := verified_hot (by decide +kernel)
private theorem interval198464 : Range fixed 198464 128 := verified_hot (by decide +kernel)
private theorem interval198592 : Range fixed 198592 128 := verified_hot (by decide +kernel)
private theorem interval198720 : Range fixed 198720 128 := verified_hot (by decide +kernel)
private theorem interval198848 : Range fixed 198848 128 := verified_hot (by decide +kernel)

theorem page191 : Range fixed 197952 1024 :=
  (((interval197952.append interval198080).append (interval198208.append interval198336)).append ((interval198464.append interval198592).append (interval198720.append interval198848)))

end Sic4.Anchor.Replay.GraphTrace
