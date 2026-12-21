import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 924993 through 926016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval924992 : Range fixed 924992 128 := verified_hot (by decide +kernel)
private theorem interval925120 : Range fixed 925120 128 := verified_hot (by decide +kernel)
private theorem interval925248 : Range fixed 925248 128 := verified_hot (by decide +kernel)
private theorem interval925376 : Range fixed 925376 128 := verified_hot (by decide +kernel)
private theorem interval925504 : Range fixed 925504 128 := verified_hot (by decide +kernel)
private theorem interval925632 : Range fixed 925632 128 := verified_hot (by decide +kernel)
private theorem interval925760 : Range fixed 925760 128 := verified_hot (by decide +kernel)
private theorem interval925888 : Range fixed 925888 128 := verified_hot (by decide +kernel)

theorem page901 : Range fixed 924992 1024 :=
  (((interval924992.append interval925120).append (interval925248.append interval925376)).append ((interval925504.append interval925632).append (interval925760.append interval925888)))

end Sic4.Anchor.Replay.GraphTrace
