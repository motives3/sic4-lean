import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 274753 through 275776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval274752 : Range fixed 274752 128 := verified_hot (by decide +kernel)
private theorem interval274880 : Range fixed 274880 128 := verified_hot (by decide +kernel)
private theorem interval275008 : Range fixed 275008 128 := verified_hot (by decide +kernel)
private theorem interval275136 : Range fixed 275136 128 := verified_hot (by decide +kernel)
private theorem interval275264 : Range fixed 275264 128 := verified_hot (by decide +kernel)
private theorem interval275392 : Range fixed 275392 128 := verified_hot (by decide +kernel)
private theorem interval275520 : Range fixed 275520 128 := verified_hot (by decide +kernel)
private theorem interval275648 : Range fixed 275648 128 := verified_hot (by decide +kernel)

theorem page266 : Range fixed 274752 1024 :=
  (((interval274752.append interval274880).append (interval275008.append interval275136)).append ((interval275264.append interval275392).append (interval275520.append interval275648)))

end Sic4.Anchor.Replay.GraphTrace
