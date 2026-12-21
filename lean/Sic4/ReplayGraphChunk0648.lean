import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 665921 through 666944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval665920 : Range fixed 665920 128 := verified_hot (by decide +kernel)
private theorem interval666048 : Range fixed 666048 128 := verified_hot (by decide +kernel)
private theorem interval666176 : Range fixed 666176 128 := verified_hot (by decide +kernel)
private theorem interval666304 : Range fixed 666304 128 := verified_hot (by decide +kernel)
private theorem interval666432 : Range fixed 666432 128 := verified_hot (by decide +kernel)
private theorem interval666560 : Range fixed 666560 128 := verified_hot (by decide +kernel)
private theorem interval666688 : Range fixed 666688 128 := verified_hot (by decide +kernel)
private theorem interval666816 : Range fixed 666816 128 := verified_hot (by decide +kernel)

theorem page648 : Range fixed 665920 1024 :=
  (((interval665920.append interval666048).append (interval666176.append interval666304)).append ((interval666432.append interval666560).append (interval666688.append interval666816)))

end Sic4.Anchor.Replay.GraphTrace
