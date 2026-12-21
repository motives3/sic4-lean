import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 332097 through 333120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval332096 : Range fixed 332096 128 := verified_hot (by decide +kernel)
private theorem interval332224 : Range fixed 332224 128 := verified_hot (by decide +kernel)
private theorem interval332352 : Range fixed 332352 128 := verified_hot (by decide +kernel)
private theorem interval332480 : Range fixed 332480 128 := verified_hot (by decide +kernel)
private theorem interval332608 : Range fixed 332608 128 := verified_hot (by decide +kernel)
private theorem interval332736 : Range fixed 332736 128 := verified_hot (by decide +kernel)
private theorem interval332864 : Range fixed 332864 128 := verified_hot (by decide +kernel)
private theorem interval332992 : Range fixed 332992 128 := verified_hot (by decide +kernel)

theorem page322 : Range fixed 332096 1024 :=
  (((interval332096.append interval332224).append (interval332352.append interval332480)).append ((interval332608.append interval332736).append (interval332864.append interval332992)))

end Sic4.Anchor.Replay.GraphTrace
