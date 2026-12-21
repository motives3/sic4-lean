import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 289089 through 290112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval289088 : Range fixed 289088 128 := verified_hot (by decide +kernel)
private theorem interval289216 : Range fixed 289216 128 := verified_hot (by decide +kernel)
private theorem interval289344 : Range fixed 289344 128 := verified_hot (by decide +kernel)
private theorem interval289472 : Range fixed 289472 128 := verified_hot (by decide +kernel)
private theorem interval289600 : Range fixed 289600 128 := verified_hot (by decide +kernel)
private theorem interval289728 : Range fixed 289728 128 := verified_hot (by decide +kernel)
private theorem interval289856 : Range fixed 289856 128 := verified_hot (by decide +kernel)
private theorem interval289984 : Range fixed 289984 128 := verified_hot (by decide +kernel)

theorem page280 : Range fixed 289088 1024 :=
  (((interval289088.append interval289216).append (interval289344.append interval289472)).append ((interval289600.append interval289728).append (interval289856.append interval289984)))

end Sic4.Anchor.Replay.GraphTrace
