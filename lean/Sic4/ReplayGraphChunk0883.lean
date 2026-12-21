import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 906561 through 907584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval906560 : Range fixed 906560 128 := verified_hot (by decide +kernel)
private theorem interval906688 : Range fixed 906688 128 := verified_hot (by decide +kernel)
private theorem interval906816 : Range fixed 906816 128 := verified_hot (by decide +kernel)
private theorem interval906944 : Range fixed 906944 128 := verified_hot (by decide +kernel)
private theorem interval907072 : Range fixed 907072 128 := verified_hot (by decide +kernel)
private theorem interval907200 : Range fixed 907200 128 := verified_hot (by decide +kernel)
private theorem interval907328 : Range fixed 907328 128 := verified_hot (by decide +kernel)
private theorem interval907456 : Range fixed 907456 128 := verified_hot (by decide +kernel)

theorem page883 : Range fixed 906560 1024 :=
  (((interval906560.append interval906688).append (interval906816.append interval906944)).append ((interval907072.append interval907200).append (interval907328.append interval907456)))

end Sic4.Anchor.Replay.GraphTrace
