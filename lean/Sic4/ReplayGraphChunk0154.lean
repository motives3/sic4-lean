import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 160065 through 161088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval160064 : Range fixed 160064 128 := verified_hot (by decide +kernel)
private theorem interval160192 : Range fixed 160192 128 := verified_hot (by decide +kernel)
private theorem interval160320 : Range fixed 160320 128 := verified_hot (by decide +kernel)
private theorem interval160448 : Range fixed 160448 128 := verified_hot (by decide +kernel)
private theorem interval160576 : Range fixed 160576 128 := verified_hot (by decide +kernel)
private theorem interval160704 : Range fixed 160704 128 := verified_hot (by decide +kernel)
private theorem interval160832 : Range fixed 160832 128 := verified_hot (by decide +kernel)
private theorem interval160960 : Range fixed 160960 128 := verified_hot (by decide +kernel)

theorem page154 : Range fixed 160064 1024 :=
  (((interval160064.append interval160192).append (interval160320.append interval160448)).append ((interval160576.append interval160704).append (interval160832.append interval160960)))

end Sic4.Anchor.Replay.GraphTrace
