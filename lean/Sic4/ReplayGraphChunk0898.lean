import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 921921 through 922944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval921920 : Range fixed 921920 128 := verified_hot (by decide +kernel)
private theorem interval922048 : Range fixed 922048 128 := verified_hot (by decide +kernel)
private theorem interval922176 : Range fixed 922176 128 := verified_hot (by decide +kernel)
private theorem interval922304 : Range fixed 922304 128 := verified_hot (by decide +kernel)
private theorem interval922432 : Range fixed 922432 128 := verified_hot (by decide +kernel)
private theorem interval922560 : Range fixed 922560 128 := verified_hot (by decide +kernel)
private theorem interval922688 : Range fixed 922688 128 := verified_hot (by decide +kernel)
private theorem interval922816 : Range fixed 922816 128 := verified_hot (by decide +kernel)

theorem page898 : Range fixed 921920 1024 :=
  (((interval921920.append interval922048).append (interval922176.append interval922304)).append ((interval922432.append interval922560).append (interval922688.append interval922816)))

end Sic4.Anchor.Replay.GraphTrace
