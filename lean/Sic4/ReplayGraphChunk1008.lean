import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1034561 through 1035584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1034560 : Range fixed 1034560 128 := verified_hot (by decide +kernel)
private theorem interval1034688 : Range fixed 1034688 128 := verified_hot (by decide +kernel)
private theorem interval1034816 : Range fixed 1034816 128 := verified_hot (by decide +kernel)
private theorem interval1034944 : Range fixed 1034944 128 := verified_hot (by decide +kernel)
private theorem interval1035072 : Range fixed 1035072 128 := verified_hot (by decide +kernel)
private theorem interval1035200 : Range fixed 1035200 128 := verified_hot (by decide +kernel)
private theorem interval1035328 : Range fixed 1035328 128 := verified_hot (by decide +kernel)
private theorem interval1035456 : Range fixed 1035456 128 := verified_hot (by decide +kernel)

theorem page1008 : Range fixed 1034560 1024 :=
  (((interval1034560.append interval1034688).append (interval1034816.append interval1034944)).append ((interval1035072.append interval1035200).append (interval1035328.append interval1035456)))

end Sic4.Anchor.Replay.GraphTrace
