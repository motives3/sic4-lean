import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 730433 through 731456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval730432 : Range fixed 730432 128 := verified_hot (by decide +kernel)
private theorem interval730560 : Range fixed 730560 128 := verified_hot (by decide +kernel)
private theorem interval730688 : Range fixed 730688 128 := verified_hot (by decide +kernel)
private theorem interval730816 : Range fixed 730816 128 := verified_hot (by decide +kernel)
private theorem interval730944 : Range fixed 730944 128 := verified_hot (by decide +kernel)
private theorem interval731072 : Range fixed 731072 128 := verified_hot (by decide +kernel)
private theorem interval731200 : Range fixed 731200 128 := verified_hot (by decide +kernel)
private theorem interval731328 : Range fixed 731328 128 := verified_hot (by decide +kernel)

theorem page711 : Range fixed 730432 1024 :=
  (((interval730432.append interval730560).append (interval730688.append interval730816)).append ((interval730944.append interval731072).append (interval731200.append interval731328)))

end Sic4.Anchor.Replay.GraphTrace
