import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 762177 through 763200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval762176 : Range fixed 762176 128 := verified_hot (by decide +kernel)
private theorem interval762304 : Range fixed 762304 128 := verified_hot (by decide +kernel)
private theorem interval762432 : Range fixed 762432 128 := verified_hot (by decide +kernel)
private theorem interval762560 : Range fixed 762560 128 := verified_hot (by decide +kernel)
private theorem interval762688 : Range fixed 762688 128 := verified_hot (by decide +kernel)
private theorem interval762816 : Range fixed 762816 128 := verified_hot (by decide +kernel)
private theorem interval762944 : Range fixed 762944 128 := verified_hot (by decide +kernel)
private theorem interval763072 : Range fixed 763072 128 := verified_hot (by decide +kernel)

theorem page742 : Range fixed 762176 1024 :=
  (((interval762176.append interval762304).append (interval762432.append interval762560)).append ((interval762688.append interval762816).append (interval762944.append interval763072)))

end Sic4.Anchor.Replay.GraphTrace
