import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4422 : Holds checkMinor 4422 4424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4424 : Holds checkMinor 4424 4426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4426 : Holds checkMinor 4426 4428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4428 : Holds checkMinor 4428 4430 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4430 : Holds checkMinor 4430 4432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4432 : Holds checkMinor 4432 4434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4434 : Holds checkMinor 4434 4436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4436 : Holds checkMinor 4436 4438 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4438 : Holds checkMinor 4438 4440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4440 : Holds checkMinor 4440 4442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4442 : Holds checkMinor 4442 4444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4444 : Holds checkMinor 4444 4446 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4446 : Holds checkMinor 4446 4448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4448 : Holds checkMinor 4448 4450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4450 : Holds checkMinor 4450 4452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4452 : Holds checkMinor 4452 4454 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4422 : Holds checkMinor 4422 4454 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4422 sectionMinor4424) (Holds.concat sectionMinor4426 sectionMinor4428)) (Holds.concat (Holds.concat sectionMinor4430 sectionMinor4432) (Holds.concat sectionMinor4434 sectionMinor4436))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4438 sectionMinor4440) (Holds.concat sectionMinor4442 sectionMinor4444)) (Holds.concat (Holds.concat sectionMinor4446 sectionMinor4448) (Holds.concat sectionMinor4450 sectionMinor4452))))

end Sic4.Anchor.Replay.Roots
