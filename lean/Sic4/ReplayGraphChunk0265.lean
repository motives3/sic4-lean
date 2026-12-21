import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 273729 through 274752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval273728 : Range fixed 273728 128 := verified_hot (by decide +kernel)
private theorem interval273856 : Range fixed 273856 128 := verified_hot (by decide +kernel)
private theorem interval273984 : Range fixed 273984 128 := verified_hot (by decide +kernel)
private theorem interval274112 : Range fixed 274112 128 := verified_hot (by decide +kernel)
private theorem interval274240 : Range fixed 274240 128 := verified_hot (by decide +kernel)
private theorem interval274368 : Range fixed 274368 128 := verified_hot (by decide +kernel)
private theorem interval274496 : Range fixed 274496 128 := verified_hot (by decide +kernel)
private theorem interval274624 : Range fixed 274624 128 := verified_hot (by decide +kernel)

theorem page265 : Range fixed 273728 1024 :=
  (((interval273728.append interval273856).append (interval273984.append interval274112)).append ((interval274240.append interval274368).append (interval274496.append interval274624)))

end Sic4.Anchor.Replay.GraphTrace
