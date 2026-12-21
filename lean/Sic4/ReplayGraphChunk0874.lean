import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 897345 through 898368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval897344 : Range fixed 897344 128 := verified_hot (by decide +kernel)
private theorem interval897472 : Range fixed 897472 128 := verified_hot (by decide +kernel)
private theorem interval897600 : Range fixed 897600 128 := verified_hot (by decide +kernel)
private theorem interval897728 : Range fixed 897728 128 := verified_hot (by decide +kernel)
private theorem interval897856 : Range fixed 897856 128 := verified_hot (by decide +kernel)
private theorem interval897984 : Range fixed 897984 128 := verified_hot (by decide +kernel)
private theorem interval898112 : Range fixed 898112 128 := verified_hot (by decide +kernel)
private theorem interval898240 : Range fixed 898240 128 := verified_hot (by decide +kernel)

theorem page874 : Range fixed 897344 1024 :=
  (((interval897344.append interval897472).append (interval897600.append interval897728)).append ((interval897856.append interval897984).append (interval898112.append interval898240)))

end Sic4.Anchor.Replay.GraphTrace
