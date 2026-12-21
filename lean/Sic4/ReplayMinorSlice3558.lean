import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3558 : Holds checkMinor 3558 3560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3560 : Holds checkMinor 3560 3562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3562 : Holds checkMinor 3562 3564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3564 : Holds checkMinor 3564 3566 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3566 : Holds checkMinor 3566 3568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3568 : Holds checkMinor 3568 3570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3570 : Holds checkMinor 3570 3572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3572 : Holds checkMinor 3572 3574 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3574 : Holds checkMinor 3574 3576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3576 : Holds checkMinor 3576 3578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3578 : Holds checkMinor 3578 3580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3580 : Holds checkMinor 3580 3582 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3582 : Holds checkMinor 3582 3584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3584 : Holds checkMinor 3584 3586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3586 : Holds checkMinor 3586 3588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3588 : Holds checkMinor 3588 3590 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3558 : Holds checkMinor 3558 3590 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3558 sectionMinor3560) (Holds.concat sectionMinor3562 sectionMinor3564)) (Holds.concat (Holds.concat sectionMinor3566 sectionMinor3568) (Holds.concat sectionMinor3570 sectionMinor3572))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3574 sectionMinor3576) (Holds.concat sectionMinor3578 sectionMinor3580)) (Holds.concat (Holds.concat sectionMinor3582 sectionMinor3584) (Holds.concat sectionMinor3586 sectionMinor3588))))

end Sic4.Anchor.Replay.Roots
