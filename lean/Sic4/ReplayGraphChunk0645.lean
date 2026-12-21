import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 662849 through 663872. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval662848 : Range fixed 662848 128 := verified_hot (by decide +kernel)
private theorem interval662976 : Range fixed 662976 128 := verified_hot (by decide +kernel)
private theorem interval663104 : Range fixed 663104 128 := verified_hot (by decide +kernel)
private theorem interval663232 : Range fixed 663232 128 := verified_hot (by decide +kernel)
private theorem interval663360 : Range fixed 663360 128 := verified_hot (by decide +kernel)
private theorem interval663488 : Range fixed 663488 128 := verified_hot (by decide +kernel)
private theorem interval663616 : Range fixed 663616 128 := verified_hot (by decide +kernel)
private theorem interval663744 : Range fixed 663744 128 := verified_hot (by decide +kernel)

theorem page645 : Range fixed 662848 1024 :=
  (((interval662848.append interval662976).append (interval663104.append interval663232)).append ((interval663360.append interval663488).append (interval663616.append interval663744)))

end Sic4.Anchor.Replay.GraphTrace
