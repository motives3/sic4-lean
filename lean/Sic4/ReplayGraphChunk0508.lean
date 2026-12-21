import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 522561 through 523584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval522560 : Range fixed 522560 128 := verified_hot (by decide +kernel)
private theorem interval522688 : Range fixed 522688 128 := verified_hot (by decide +kernel)
private theorem interval522816 : Range fixed 522816 128 := verified_hot (by decide +kernel)
private theorem interval522944 : Range fixed 522944 128 := verified_hot (by decide +kernel)
private theorem interval523072 : Range fixed 523072 128 := verified_hot (by decide +kernel)
private theorem interval523200 : Range fixed 523200 128 := verified_hot (by decide +kernel)
private theorem interval523328 : Range fixed 523328 128 := verified_hot (by decide +kernel)
private theorem interval523456 : Range fixed 523456 128 := verified_hot (by decide +kernel)

theorem page508 : Range fixed 522560 1024 :=
  (((interval522560.append interval522688).append (interval522816.append interval522944)).append ((interval523072.append interval523200).append (interval523328.append interval523456)))

end Sic4.Anchor.Replay.GraphTrace
