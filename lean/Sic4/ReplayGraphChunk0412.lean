import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 424257 through 425280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval424256 : Range fixed 424256 128 := verified_hot (by decide +kernel)
private theorem interval424384 : Range fixed 424384 128 := verified_hot (by decide +kernel)
private theorem interval424512 : Range fixed 424512 128 := verified_hot (by decide +kernel)
private theorem interval424640 : Range fixed 424640 128 := verified_hot (by decide +kernel)
private theorem interval424768 : Range fixed 424768 128 := verified_hot (by decide +kernel)
private theorem interval424896 : Range fixed 424896 128 := verified_hot (by decide +kernel)
private theorem interval425024 : Range fixed 425024 128 := verified_hot (by decide +kernel)
private theorem interval425152 : Range fixed 425152 128 := verified_hot (by decide +kernel)

theorem page412 : Range fixed 424256 1024 :=
  (((interval424256.append interval424384).append (interval424512.append interval424640)).append ((interval424768.append interval424896).append (interval425024.append interval425152)))

end Sic4.Anchor.Replay.GraphTrace
