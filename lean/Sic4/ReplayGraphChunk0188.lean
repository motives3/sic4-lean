import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 194881 through 195904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval194880 : Range fixed 194880 128 := verified_hot (by decide +kernel)
private theorem interval195008 : Range fixed 195008 128 := verified_hot (by decide +kernel)
private theorem interval195136 : Range fixed 195136 128 := verified_hot (by decide +kernel)
private theorem interval195264 : Range fixed 195264 128 := verified_hot (by decide +kernel)
private theorem interval195392 : Range fixed 195392 128 := verified_hot (by decide +kernel)
private theorem interval195520 : Range fixed 195520 128 := verified_hot (by decide +kernel)
private theorem interval195648 : Range fixed 195648 128 := verified_hot (by decide +kernel)
private theorem interval195776 : Range fixed 195776 128 := verified_hot (by decide +kernel)

theorem page188 : Range fixed 194880 1024 :=
  (((interval194880.append interval195008).append (interval195136.append interval195264)).append ((interval195392.append interval195520).append (interval195648.append interval195776)))

end Sic4.Anchor.Replay.GraphTrace
