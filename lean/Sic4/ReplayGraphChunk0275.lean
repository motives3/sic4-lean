import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 283969 through 284992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval283968 : Range fixed 283968 128 := verified_hot (by decide +kernel)
private theorem interval284096 : Range fixed 284096 128 := verified_hot (by decide +kernel)
private theorem interval284224 : Range fixed 284224 128 := verified_hot (by decide +kernel)
private theorem interval284352 : Range fixed 284352 128 := verified_hot (by decide +kernel)
private theorem interval284480 : Range fixed 284480 128 := verified_hot (by decide +kernel)
private theorem interval284608 : Range fixed 284608 128 := verified_hot (by decide +kernel)
private theorem interval284736 : Range fixed 284736 128 := verified_hot (by decide +kernel)
private theorem interval284864 : Range fixed 284864 128 := verified_hot (by decide +kernel)

theorem page275 : Range fixed 283968 1024 :=
  (((interval283968.append interval284096).append (interval284224.append interval284352)).append ((interval284480.append interval284608).append (interval284736.append interval284864)))

end Sic4.Anchor.Replay.GraphTrace
