import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 371009 through 372032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval371008 : Range fixed 371008 128 := verified_hot (by decide +kernel)
private theorem interval371136 : Range fixed 371136 128 := verified_hot (by decide +kernel)
private theorem interval371264 : Range fixed 371264 128 := verified_hot (by decide +kernel)
private theorem interval371392 : Range fixed 371392 128 := verified_hot (by decide +kernel)
private theorem interval371520 : Range fixed 371520 128 := verified_hot (by decide +kernel)
private theorem interval371648 : Range fixed 371648 128 := verified_hot (by decide +kernel)
private theorem interval371776 : Range fixed 371776 128 := verified_hot (by decide +kernel)
private theorem interval371904 : Range fixed 371904 128 := verified_hot (by decide +kernel)

theorem page360 : Range fixed 371008 1024 :=
  (((interval371008.append interval371136).append (interval371264.append interval371392)).append ((interval371520.append interval371648).append (interval371776.append interval371904)))

end Sic4.Anchor.Replay.GraphTrace
