import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 409921 through 410944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval409920 : Range fixed 409920 128 := verified_hot (by decide +kernel)
private theorem interval410048 : Range fixed 410048 128 := verified_hot (by decide +kernel)
private theorem interval410176 : Range fixed 410176 128 := verified_hot (by decide +kernel)
private theorem interval410304 : Range fixed 410304 128 := verified_hot (by decide +kernel)
private theorem interval410432 : Range fixed 410432 128 := verified_hot (by decide +kernel)
private theorem interval410560 : Range fixed 410560 128 := verified_hot (by decide +kernel)
private theorem interval410688 : Range fixed 410688 128 := verified_hot (by decide +kernel)
private theorem interval410816 : Range fixed 410816 128 := verified_hot (by decide +kernel)

theorem page398 : Range fixed 409920 1024 :=
  (((interval409920.append interval410048).append (interval410176.append interval410304)).append ((interval410432.append interval410560).append (interval410688.append interval410816)))

end Sic4.Anchor.Replay.GraphTrace
