import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 362817 through 363840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval362816 : Range fixed 362816 128 := verified_hot (by decide +kernel)
private theorem interval362944 : Range fixed 362944 128 := verified_hot (by decide +kernel)
private theorem interval363072 : Range fixed 363072 128 := verified_hot (by decide +kernel)
private theorem interval363200 : Range fixed 363200 128 := verified_hot (by decide +kernel)
private theorem interval363328 : Range fixed 363328 128 := verified_hot (by decide +kernel)
private theorem interval363456 : Range fixed 363456 128 := verified_hot (by decide +kernel)
private theorem interval363584 : Range fixed 363584 128 := verified_hot (by decide +kernel)
private theorem interval363712 : Range fixed 363712 128 := verified_hot (by decide +kernel)

theorem page352 : Range fixed 362816 1024 :=
  (((interval362816.append interval362944).append (interval363072.append interval363200)).append ((interval363328.append interval363456).append (interval363584.append interval363712)))

end Sic4.Anchor.Replay.GraphTrace
