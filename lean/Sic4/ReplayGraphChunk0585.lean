import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 601409 through 602432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval601408 : Range fixed 601408 128 := verified_hot (by decide +kernel)
private theorem interval601536 : Range fixed 601536 128 := verified_hot (by decide +kernel)
private theorem interval601664 : Range fixed 601664 128 := verified_hot (by decide +kernel)
private theorem interval601792 : Range fixed 601792 128 := verified_hot (by decide +kernel)
private theorem interval601920 : Range fixed 601920 128 := verified_hot (by decide +kernel)
private theorem interval602048 : Range fixed 602048 128 := verified_hot (by decide +kernel)
private theorem interval602176 : Range fixed 602176 128 := verified_hot (by decide +kernel)
private theorem interval602304 : Range fixed 602304 128 := verified_hot (by decide +kernel)

theorem page585 : Range fixed 601408 1024 :=
  (((interval601408.append interval601536).append (interval601664.append interval601792)).append ((interval601920.append interval602048).append (interval602176.append interval602304)))

end Sic4.Anchor.Replay.GraphTrace
