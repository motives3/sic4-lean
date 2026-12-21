import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 825665 through 826688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval825664 : Range fixed 825664 128 := verified_hot (by decide +kernel)
private theorem interval825792 : Range fixed 825792 128 := verified_hot (by decide +kernel)
private theorem interval825920 : Range fixed 825920 128 := verified_hot (by decide +kernel)
private theorem interval826048 : Range fixed 826048 128 := verified_hot (by decide +kernel)
private theorem interval826176 : Range fixed 826176 128 := verified_hot (by decide +kernel)
private theorem interval826304 : Range fixed 826304 128 := verified_hot (by decide +kernel)
private theorem interval826432 : Range fixed 826432 128 := verified_hot (by decide +kernel)
private theorem interval826560 : Range fixed 826560 128 := verified_hot (by decide +kernel)

theorem page804 : Range fixed 825664 1024 :=
  (((interval825664.append interval825792).append (interval825920.append interval826048)).append ((interval826176.append interval826304).append (interval826432.append interval826560)))

end Sic4.Anchor.Replay.GraphTrace
