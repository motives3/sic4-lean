import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3526 : Holds checkMinor 3526 3528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3528 : Holds checkMinor 3528 3530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3530 : Holds checkMinor 3530 3532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3532 : Holds checkMinor 3532 3534 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3534 : Holds checkMinor 3534 3536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3536 : Holds checkMinor 3536 3538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3538 : Holds checkMinor 3538 3540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3540 : Holds checkMinor 3540 3542 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3542 : Holds checkMinor 3542 3544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3544 : Holds checkMinor 3544 3546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3546 : Holds checkMinor 3546 3548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3548 : Holds checkMinor 3548 3550 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3550 : Holds checkMinor 3550 3552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3552 : Holds checkMinor 3552 3554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3554 : Holds checkMinor 3554 3556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3556 : Holds checkMinor 3556 3558 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3526 : Holds checkMinor 3526 3558 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3526 sectionMinor3528) (Holds.concat sectionMinor3530 sectionMinor3532)) (Holds.concat (Holds.concat sectionMinor3534 sectionMinor3536) (Holds.concat sectionMinor3538 sectionMinor3540))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3542 sectionMinor3544) (Holds.concat sectionMinor3546 sectionMinor3548)) (Holds.concat (Holds.concat sectionMinor3550 sectionMinor3552) (Holds.concat sectionMinor3554 sectionMinor3556))))

end Sic4.Anchor.Replay.Roots
