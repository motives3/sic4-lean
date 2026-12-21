import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 154945 through 155968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval154944 : Range fixed 154944 128 := verified_hot (by decide +kernel)
private theorem interval155072 : Range fixed 155072 128 := verified_hot (by decide +kernel)
private theorem interval155200 : Range fixed 155200 128 := verified_hot (by decide +kernel)
private theorem interval155328 : Range fixed 155328 128 := verified_hot (by decide +kernel)
private theorem interval155456 : Range fixed 155456 128 := verified_hot (by decide +kernel)
private theorem interval155584 : Range fixed 155584 128 := verified_hot (by decide +kernel)
private theorem interval155712 : Range fixed 155712 128 := verified_hot (by decide +kernel)
private theorem interval155840 : Range fixed 155840 128 := verified_hot (by decide +kernel)

theorem page149 : Range fixed 154944 1024 :=
  (((interval154944.append interval155072).append (interval155200.append interval155328)).append ((interval155456.append interval155584).append (interval155712.append interval155840)))

end Sic4.Anchor.Replay.GraphTrace
