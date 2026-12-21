import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 713025 through 714048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval713024 : Range fixed 713024 128 := verified_hot (by decide +kernel)
private theorem interval713152 : Range fixed 713152 128 := verified_hot (by decide +kernel)
private theorem interval713280 : Range fixed 713280 128 := verified_hot (by decide +kernel)
private theorem interval713408 : Range fixed 713408 128 := verified_hot (by decide +kernel)
private theorem interval713536 : Range fixed 713536 128 := verified_hot (by decide +kernel)
private theorem interval713664 : Range fixed 713664 128 := verified_hot (by decide +kernel)
private theorem interval713792 : Range fixed 713792 128 := verified_hot (by decide +kernel)
private theorem interval713920 : Range fixed 713920 128 := verified_hot (by decide +kernel)

theorem page694 : Range fixed 713024 1024 :=
  (((interval713024.append interval713152).append (interval713280.append interval713408)).append ((interval713536.append interval713664).append (interval713792.append interval713920)))

end Sic4.Anchor.Replay.GraphTrace
