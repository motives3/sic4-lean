import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 363841 through 364864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval363840 : Range fixed 363840 128 := verified_hot (by decide +kernel)
private theorem interval363968 : Range fixed 363968 128 := verified_hot (by decide +kernel)
private theorem interval364096 : Range fixed 364096 128 := verified_hot (by decide +kernel)
private theorem interval364224 : Range fixed 364224 128 := verified_hot (by decide +kernel)
private theorem interval364352 : Range fixed 364352 128 := verified_hot (by decide +kernel)
private theorem interval364480 : Range fixed 364480 128 := verified_hot (by decide +kernel)
private theorem interval364608 : Range fixed 364608 128 := verified_hot (by decide +kernel)
private theorem interval364736 : Range fixed 364736 128 := verified_hot (by decide +kernel)

theorem page353 : Range fixed 363840 1024 :=
  (((interval363840.append interval363968).append (interval364096.append interval364224)).append ((interval364352.append interval364480).append (interval364608.append interval364736)))

end Sic4.Anchor.Replay.GraphTrace
