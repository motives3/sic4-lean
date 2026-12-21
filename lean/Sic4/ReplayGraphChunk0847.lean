import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 869697 through 870720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval869696 : Range fixed 869696 128 := verified_hot (by decide +kernel)
private theorem interval869824 : Range fixed 869824 128 := verified_hot (by decide +kernel)
private theorem interval869952 : Range fixed 869952 128 := verified_hot (by decide +kernel)
private theorem interval870080 : Range fixed 870080 128 := verified_hot (by decide +kernel)
private theorem interval870208 : Range fixed 870208 128 := verified_hot (by decide +kernel)
private theorem interval870336 : Range fixed 870336 128 := verified_hot (by decide +kernel)
private theorem interval870464 : Range fixed 870464 128 := verified_hot (by decide +kernel)
private theorem interval870592 : Range fixed 870592 128 := verified_hot (by decide +kernel)

theorem page847 : Range fixed 869696 1024 :=
  (((interval869696.append interval869824).append (interval869952.append interval870080)).append ((interval870208.append interval870336).append (interval870464.append interval870592)))

end Sic4.Anchor.Replay.GraphTrace
