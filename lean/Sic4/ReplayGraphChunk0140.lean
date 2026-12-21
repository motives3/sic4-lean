import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 145729 through 146752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval145728 : Range fixed 145728 128 := verified_hot (by decide +kernel)
private theorem interval145856 : Range fixed 145856 128 := verified_hot (by decide +kernel)
private theorem interval145984 : Range fixed 145984 128 := verified_hot (by decide +kernel)
private theorem interval146112 : Range fixed 146112 128 := verified_hot (by decide +kernel)
private theorem interval146240 : Range fixed 146240 128 := verified_hot (by decide +kernel)
private theorem interval146368 : Range fixed 146368 128 := verified_hot (by decide +kernel)
private theorem interval146496 : Range fixed 146496 128 := verified_hot (by decide +kernel)
private theorem interval146624 : Range fixed 146624 128 := verified_hot (by decide +kernel)

theorem page140 : Range fixed 145728 1024 :=
  (((interval145728.append interval145856).append (interval145984.append interval146112)).append ((interval146240.append interval146368).append (interval146496.append interval146624)))

end Sic4.Anchor.Replay.GraphTrace
