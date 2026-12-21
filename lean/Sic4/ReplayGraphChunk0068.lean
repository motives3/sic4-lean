import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 72001 through 73024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval72000 : Range fixed 72000 128 := verified_hot (by decide +kernel)
private theorem interval72128 : Range fixed 72128 128 := verified_hot (by decide +kernel)
private theorem interval72256 : Range fixed 72256 128 := verified_hot (by decide +kernel)
private theorem interval72384 : Range fixed 72384 128 := verified_hot (by decide +kernel)
private theorem interval72512 : Range fixed 72512 128 := verified_hot (by decide +kernel)
private theorem interval72640 : Range fixed 72640 128 := verified_hot (by decide +kernel)
private theorem interval72768 : Range fixed 72768 128 := verified_hot (by decide +kernel)
private theorem interval72896 : Range fixed 72896 128 := verified_hot (by decide +kernel)

theorem page68 : Range fixed 72000 1024 :=
  (((interval72000.append interval72128).append (interval72256.append interval72384)).append ((interval72512.append interval72640).append (interval72768.append interval72896)))

end Sic4.Anchor.Replay.GraphTrace
