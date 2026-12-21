import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 709953 through 710976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval709952 : Range fixed 709952 128 := verified_hot (by decide +kernel)
private theorem interval710080 : Range fixed 710080 128 := verified_hot (by decide +kernel)
private theorem interval710208 : Range fixed 710208 128 := verified_hot (by decide +kernel)
private theorem interval710336 : Range fixed 710336 128 := verified_hot (by decide +kernel)
private theorem interval710464 : Range fixed 710464 128 := verified_hot (by decide +kernel)
private theorem interval710592 : Range fixed 710592 128 := verified_hot (by decide +kernel)
private theorem interval710720 : Range fixed 710720 128 := verified_hot (by decide +kernel)
private theorem interval710848 : Range fixed 710848 128 := verified_hot (by decide +kernel)

theorem page691 : Range fixed 709952 1024 :=
  (((interval709952.append interval710080).append (interval710208.append interval710336)).append ((interval710464.append interval710592).append (interval710720.append interval710848)))

end Sic4.Anchor.Replay.GraphTrace
