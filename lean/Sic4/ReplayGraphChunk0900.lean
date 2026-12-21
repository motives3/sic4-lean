import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 923969 through 924992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval923968 : Range fixed 923968 128 := verified_hot (by decide +kernel)
private theorem interval924096 : Range fixed 924096 128 := verified_hot (by decide +kernel)
private theorem interval924224 : Range fixed 924224 128 := verified_hot (by decide +kernel)
private theorem interval924352 : Range fixed 924352 128 := verified_hot (by decide +kernel)
private theorem interval924480 : Range fixed 924480 128 := verified_hot (by decide +kernel)
private theorem interval924608 : Range fixed 924608 128 := verified_hot (by decide +kernel)
private theorem interval924736 : Range fixed 924736 128 := verified_hot (by decide +kernel)
private theorem interval924864 : Range fixed 924864 128 := verified_hot (by decide +kernel)

theorem page900 : Range fixed 923968 1024 :=
  (((interval923968.append interval924096).append (interval924224.append interval924352)).append ((interval924480.append interval924608).append (interval924736.append interval924864)))

end Sic4.Anchor.Replay.GraphTrace
