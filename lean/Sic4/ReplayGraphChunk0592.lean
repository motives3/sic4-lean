import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 608577 through 609600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval608576 : Range fixed 608576 128 := verified_hot (by decide +kernel)
private theorem interval608704 : Range fixed 608704 128 := verified_hot (by decide +kernel)
private theorem interval608832 : Range fixed 608832 128 := verified_hot (by decide +kernel)
private theorem interval608960 : Range fixed 608960 128 := verified_hot (by decide +kernel)
private theorem interval609088 : Range fixed 609088 128 := verified_hot (by decide +kernel)
private theorem interval609216 : Range fixed 609216 128 := verified_hot (by decide +kernel)
private theorem interval609344 : Range fixed 609344 128 := verified_hot (by decide +kernel)
private theorem interval609472 : Range fixed 609472 128 := verified_hot (by decide +kernel)

theorem page592 : Range fixed 608576 1024 :=
  (((interval608576.append interval608704).append (interval608832.append interval608960)).append ((interval609088.append interval609216).append (interval609344.append interval609472)))

end Sic4.Anchor.Replay.GraphTrace
