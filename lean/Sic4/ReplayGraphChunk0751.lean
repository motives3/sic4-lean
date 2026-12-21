import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 771393 through 772416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval771392 : Range fixed 771392 128 := verified_hot (by decide +kernel)
private theorem interval771520 : Range fixed 771520 128 := verified_hot (by decide +kernel)
private theorem interval771648 : Range fixed 771648 128 := verified_hot (by decide +kernel)
private theorem interval771776 : Range fixed 771776 128 := verified_hot (by decide +kernel)
private theorem interval771904 : Range fixed 771904 128 := verified_hot (by decide +kernel)
private theorem interval772032 : Range fixed 772032 128 := verified_hot (by decide +kernel)
private theorem interval772160 : Range fixed 772160 128 := verified_hot (by decide +kernel)
private theorem interval772288 : Range fixed 772288 128 := verified_hot (by decide +kernel)

theorem page751 : Range fixed 771392 1024 :=
  (((interval771392.append interval771520).append (interval771648.append interval771776)).append ((interval771904.append interval772032).append (interval772160.append interval772288)))

end Sic4.Anchor.Replay.GraphTrace
