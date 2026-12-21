import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 153921 through 154944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval153920 : Range fixed 153920 128 := verified_hot (by decide +kernel)
private theorem interval154048 : Range fixed 154048 128 := verified_hot (by decide +kernel)
private theorem interval154176 : Range fixed 154176 128 := verified_hot (by decide +kernel)
private theorem interval154304 : Range fixed 154304 128 := verified_hot (by decide +kernel)
private theorem interval154432 : Range fixed 154432 128 := verified_hot (by decide +kernel)
private theorem interval154560 : Range fixed 154560 128 := verified_hot (by decide +kernel)
private theorem interval154688 : Range fixed 154688 128 := verified_hot (by decide +kernel)
private theorem interval154816 : Range fixed 154816 128 := verified_hot (by decide +kernel)

theorem page148 : Range fixed 153920 1024 :=
  (((interval153920.append interval154048).append (interval154176.append interval154304)).append ((interval154432.append interval154560).append (interval154688.append interval154816)))

end Sic4.Anchor.Replay.GraphTrace
