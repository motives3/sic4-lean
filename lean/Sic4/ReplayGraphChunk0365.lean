import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 376129 through 377152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval376128 : Range fixed 376128 128 := verified_hot (by decide +kernel)
private theorem interval376256 : Range fixed 376256 128 := verified_hot (by decide +kernel)
private theorem interval376384 : Range fixed 376384 128 := verified_hot (by decide +kernel)
private theorem interval376512 : Range fixed 376512 128 := verified_hot (by decide +kernel)
private theorem interval376640 : Range fixed 376640 128 := verified_hot (by decide +kernel)
private theorem interval376768 : Range fixed 376768 128 := verified_hot (by decide +kernel)
private theorem interval376896 : Range fixed 376896 128 := verified_hot (by decide +kernel)
private theorem interval377024 : Range fixed 377024 128 := verified_hot (by decide +kernel)

theorem page365 : Range fixed 376128 1024 :=
  (((interval376128.append interval376256).append (interval376384.append interval376512)).append ((interval376640.append interval376768).append (interval376896.append interval377024)))

end Sic4.Anchor.Replay.GraphTrace
