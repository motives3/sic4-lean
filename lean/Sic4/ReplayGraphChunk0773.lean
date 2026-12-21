import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 793921 through 794944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval793920 : Range fixed 793920 128 := verified_hot (by decide +kernel)
private theorem interval794048 : Range fixed 794048 128 := verified_hot (by decide +kernel)
private theorem interval794176 : Range fixed 794176 128 := verified_hot (by decide +kernel)
private theorem interval794304 : Range fixed 794304 128 := verified_hot (by decide +kernel)
private theorem interval794432 : Range fixed 794432 128 := verified_hot (by decide +kernel)
private theorem interval794560 : Range fixed 794560 128 := verified_hot (by decide +kernel)
private theorem interval794688 : Range fixed 794688 128 := verified_hot (by decide +kernel)
private theorem interval794816 : Range fixed 794816 128 := verified_hot (by decide +kernel)

theorem page773 : Range fixed 793920 1024 :=
  (((interval793920.append interval794048).append (interval794176.append interval794304)).append ((interval794432.append interval794560).append (interval794688.append interval794816)))

end Sic4.Anchor.Replay.GraphTrace
