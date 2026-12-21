import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 634177 through 635200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval634176 : Range fixed 634176 128 := verified_hot (by decide +kernel)
private theorem interval634304 : Range fixed 634304 128 := verified_hot (by decide +kernel)
private theorem interval634432 : Range fixed 634432 128 := verified_hot (by decide +kernel)
private theorem interval634560 : Range fixed 634560 128 := verified_hot (by decide +kernel)
private theorem interval634688 : Range fixed 634688 128 := verified_hot (by decide +kernel)
private theorem interval634816 : Range fixed 634816 128 := verified_hot (by decide +kernel)
private theorem interval634944 : Range fixed 634944 128 := verified_hot (by decide +kernel)
private theorem interval635072 : Range fixed 635072 128 := verified_hot (by decide +kernel)

theorem page617 : Range fixed 634176 1024 :=
  (((interval634176.append interval634304).append (interval634432.append interval634560)).append ((interval634688.append interval634816).append (interval634944.append interval635072)))

end Sic4.Anchor.Replay.GraphTrace
