import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 640321 through 641344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval640320 : Range fixed 640320 128 := verified_hot (by decide +kernel)
private theorem interval640448 : Range fixed 640448 128 := verified_hot (by decide +kernel)
private theorem interval640576 : Range fixed 640576 128 := verified_hot (by decide +kernel)
private theorem interval640704 : Range fixed 640704 128 := verified_hot (by decide +kernel)
private theorem interval640832 : Range fixed 640832 128 := verified_hot (by decide +kernel)
private theorem interval640960 : Range fixed 640960 128 := verified_hot (by decide +kernel)
private theorem interval641088 : Range fixed 641088 128 := verified_hot (by decide +kernel)
private theorem interval641216 : Range fixed 641216 128 := verified_hot (by decide +kernel)

theorem page623 : Range fixed 640320 1024 :=
  (((interval640320.append interval640448).append (interval640576.append interval640704)).append ((interval640832.append interval640960).append (interval641088.append interval641216)))

end Sic4.Anchor.Replay.GraphTrace
