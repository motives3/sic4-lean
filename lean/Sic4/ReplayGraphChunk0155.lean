import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 161089 through 162112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval161088 : Range fixed 161088 128 := verified_hot (by decide +kernel)
private theorem interval161216 : Range fixed 161216 128 := verified_hot (by decide +kernel)
private theorem interval161344 : Range fixed 161344 128 := verified_hot (by decide +kernel)
private theorem interval161472 : Range fixed 161472 128 := verified_hot (by decide +kernel)
private theorem interval161600 : Range fixed 161600 128 := verified_hot (by decide +kernel)
private theorem interval161728 : Range fixed 161728 128 := verified_hot (by decide +kernel)
private theorem interval161856 : Range fixed 161856 128 := verified_hot (by decide +kernel)
private theorem interval161984 : Range fixed 161984 128 := verified_hot (by decide +kernel)

theorem page155 : Range fixed 161088 1024 :=
  (((interval161088.append interval161216).append (interval161344.append interval161472)).append ((interval161600.append interval161728).append (interval161856.append interval161984)))

end Sic4.Anchor.Replay.GraphTrace
