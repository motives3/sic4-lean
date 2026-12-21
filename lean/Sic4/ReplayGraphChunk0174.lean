import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 180545 through 181568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval180544 : Range fixed 180544 128 := verified_hot (by decide +kernel)
private theorem interval180672 : Range fixed 180672 128 := verified_hot (by decide +kernel)
private theorem interval180800 : Range fixed 180800 128 := verified_hot (by decide +kernel)
private theorem interval180928 : Range fixed 180928 128 := verified_hot (by decide +kernel)
private theorem interval181056 : Range fixed 181056 128 := verified_hot (by decide +kernel)
private theorem interval181184 : Range fixed 181184 128 := verified_hot (by decide +kernel)
private theorem interval181312 : Range fixed 181312 128 := verified_hot (by decide +kernel)
private theorem interval181440 : Range fixed 181440 128 := verified_hot (by decide +kernel)

theorem page174 : Range fixed 180544 1024 :=
  (((interval180544.append interval180672).append (interval180800.append interval180928)).append ((interval181056.append interval181184).append (interval181312.append interval181440)))

end Sic4.Anchor.Replay.GraphTrace
