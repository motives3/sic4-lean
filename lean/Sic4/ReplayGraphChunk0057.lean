import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 60737 through 61760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval60736 : Range fixed 60736 128 := verified_hot (by decide +kernel)
private theorem interval60864 : Range fixed 60864 128 := verified_hot (by decide +kernel)
private theorem interval60992 : Range fixed 60992 128 := verified_hot (by decide +kernel)
private theorem interval61120 : Range fixed 61120 128 := verified_hot (by decide +kernel)
private theorem interval61248 : Range fixed 61248 128 := verified_hot (by decide +kernel)
private theorem interval61376 : Range fixed 61376 128 := verified_hot (by decide +kernel)
private theorem interval61504 : Range fixed 61504 128 := verified_hot (by decide +kernel)
private theorem interval61632 : Range fixed 61632 128 := verified_hot (by decide +kernel)

theorem page57 : Range fixed 60736 1024 :=
  (((interval60736.append interval60864).append (interval60992.append interval61120)).append ((interval61248.append interval61376).append (interval61504.append interval61632)))

end Sic4.Anchor.Replay.GraphTrace
