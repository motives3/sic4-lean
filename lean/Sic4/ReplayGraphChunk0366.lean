import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 377153 through 378176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval377152 : Range fixed 377152 128 := verified_hot (by decide +kernel)
private theorem interval377280 : Range fixed 377280 128 := verified_hot (by decide +kernel)
private theorem interval377408 : Range fixed 377408 128 := verified_hot (by decide +kernel)
private theorem interval377536 : Range fixed 377536 128 := verified_hot (by decide +kernel)
private theorem interval377664 : Range fixed 377664 128 := verified_hot (by decide +kernel)
private theorem interval377792 : Range fixed 377792 128 := verified_hot (by decide +kernel)
private theorem interval377920 : Range fixed 377920 128 := verified_hot (by decide +kernel)
private theorem interval378048 : Range fixed 378048 128 := verified_hot (by decide +kernel)

theorem page366 : Range fixed 377152 1024 :=
  (((interval377152.append interval377280).append (interval377408.append interval377536)).append ((interval377664.append interval377792).append (interval377920.append interval378048)))

end Sic4.Anchor.Replay.GraphTrace
