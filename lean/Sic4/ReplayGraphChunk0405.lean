import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 417089 through 418112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval417088 : Range fixed 417088 128 := verified_hot (by decide +kernel)
private theorem interval417216 : Range fixed 417216 128 := verified_hot (by decide +kernel)
private theorem interval417344 : Range fixed 417344 128 := verified_hot (by decide +kernel)
private theorem interval417472 : Range fixed 417472 128 := verified_hot (by decide +kernel)
private theorem interval417600 : Range fixed 417600 128 := verified_hot (by decide +kernel)
private theorem interval417728 : Range fixed 417728 128 := verified_hot (by decide +kernel)
private theorem interval417856 : Range fixed 417856 128 := verified_hot (by decide +kernel)
private theorem interval417984 : Range fixed 417984 128 := verified_hot (by decide +kernel)

theorem page405 : Range fixed 417088 1024 :=
  (((interval417088.append interval417216).append (interval417344.append interval417472)).append ((interval417600.append interval417728).append (interval417856.append interval417984)))

end Sic4.Anchor.Replay.GraphTrace
