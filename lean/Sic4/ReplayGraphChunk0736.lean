import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 756033 through 757056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval756032 : Range fixed 756032 128 := verified_hot (by decide +kernel)
private theorem interval756160 : Range fixed 756160 128 := verified_hot (by decide +kernel)
private theorem interval756288 : Range fixed 756288 128 := verified_hot (by decide +kernel)
private theorem interval756416 : Range fixed 756416 128 := verified_hot (by decide +kernel)
private theorem interval756544 : Range fixed 756544 128 := verified_hot (by decide +kernel)
private theorem interval756672 : Range fixed 756672 128 := verified_hot (by decide +kernel)
private theorem interval756800 : Range fixed 756800 128 := verified_hot (by decide +kernel)
private theorem interval756928 : Range fixed 756928 128 := verified_hot (by decide +kernel)

theorem page736 : Range fixed 756032 1024 :=
  (((interval756032.append interval756160).append (interval756288.append interval756416)).append ((interval756544.append interval756672).append (interval756800.append interval756928)))

end Sic4.Anchor.Replay.GraphTrace
