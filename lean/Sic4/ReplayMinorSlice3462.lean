import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3462 : Holds checkMinor 3462 3464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3464 : Holds checkMinor 3464 3466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3466 : Holds checkMinor 3466 3468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3468 : Holds checkMinor 3468 3470 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3470 : Holds checkMinor 3470 3472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3472 : Holds checkMinor 3472 3474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3474 : Holds checkMinor 3474 3476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3476 : Holds checkMinor 3476 3478 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3478 : Holds checkMinor 3478 3480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3480 : Holds checkMinor 3480 3482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3482 : Holds checkMinor 3482 3484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3484 : Holds checkMinor 3484 3486 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3486 : Holds checkMinor 3486 3488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3488 : Holds checkMinor 3488 3490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3490 : Holds checkMinor 3490 3492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3492 : Holds checkMinor 3492 3494 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3462 : Holds checkMinor 3462 3494 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3462 sectionMinor3464) (Holds.concat sectionMinor3466 sectionMinor3468)) (Holds.concat (Holds.concat sectionMinor3470 sectionMinor3472) (Holds.concat sectionMinor3474 sectionMinor3476))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3478 sectionMinor3480) (Holds.concat sectionMinor3482 sectionMinor3484)) (Holds.concat (Holds.concat sectionMinor3486 sectionMinor3488) (Holds.concat sectionMinor3490 sectionMinor3492))))

end Sic4.Anchor.Replay.Roots
