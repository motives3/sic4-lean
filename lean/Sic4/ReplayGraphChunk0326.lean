import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 336193 through 337216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval336192 : Range fixed 336192 128 := verified_hot (by decide +kernel)
private theorem interval336320 : Range fixed 336320 128 := verified_hot (by decide +kernel)
private theorem interval336448 : Range fixed 336448 128 := verified_hot (by decide +kernel)
private theorem interval336576 : Range fixed 336576 128 := verified_hot (by decide +kernel)
private theorem interval336704 : Range fixed 336704 128 := verified_hot (by decide +kernel)
private theorem interval336832 : Range fixed 336832 128 := verified_hot (by decide +kernel)
private theorem interval336960 : Range fixed 336960 128 := verified_hot (by decide +kernel)
private theorem interval337088 : Range fixed 337088 128 := verified_hot (by decide +kernel)

theorem page326 : Range fixed 336192 1024 :=
  (((interval336192.append interval336320).append (interval336448.append interval336576)).append ((interval336704.append interval336832).append (interval336960.append interval337088)))

end Sic4.Anchor.Replay.GraphTrace
