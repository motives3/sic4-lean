import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 650561 through 651584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval650560 : Range fixed 650560 128 := verified_hot (by decide +kernel)
private theorem interval650688 : Range fixed 650688 128 := verified_hot (by decide +kernel)
private theorem interval650816 : Range fixed 650816 128 := verified_hot (by decide +kernel)
private theorem interval650944 : Range fixed 650944 128 := verified_hot (by decide +kernel)
private theorem interval651072 : Range fixed 651072 128 := verified_hot (by decide +kernel)
private theorem interval651200 : Range fixed 651200 128 := verified_hot (by decide +kernel)
private theorem interval651328 : Range fixed 651328 128 := verified_hot (by decide +kernel)
private theorem interval651456 : Range fixed 651456 128 := verified_hot (by decide +kernel)

theorem page633 : Range fixed 650560 1024 :=
  (((interval650560.append interval650688).append (interval650816.append interval650944)).append ((interval651072.append interval651200).append (interval651328.append interval651456)))

end Sic4.Anchor.Replay.GraphTrace
