import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 965953 through 966976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval965952 : Range fixed 965952 128 := verified_hot (by decide +kernel)
private theorem interval966080 : Range fixed 966080 128 := verified_hot (by decide +kernel)
private theorem interval966208 : Range fixed 966208 128 := verified_hot (by decide +kernel)
private theorem interval966336 : Range fixed 966336 128 := verified_hot (by decide +kernel)
private theorem interval966464 : Range fixed 966464 128 := verified_hot (by decide +kernel)
private theorem interval966592 : Range fixed 966592 128 := verified_hot (by decide +kernel)
private theorem interval966720 : Range fixed 966720 128 := verified_hot (by decide +kernel)
private theorem interval966848 : Range fixed 966848 128 := verified_hot (by decide +kernel)

theorem page941 : Range fixed 965952 1024 :=
  (((interval965952.append interval966080).append (interval966208.append interval966336)).append ((interval966464.append interval966592).append (interval966720.append interval966848)))

end Sic4.Anchor.Replay.GraphTrace
