import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5574 : Holds checkMinor 5574 5576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5576 : Holds checkMinor 5576 5578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5578 : Holds checkMinor 5578 5580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5580 : Holds checkMinor 5580 5582 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5582 : Holds checkMinor 5582 5584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5584 : Holds checkMinor 5584 5586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5586 : Holds checkMinor 5586 5588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5588 : Holds checkMinor 5588 5590 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5590 : Holds checkMinor 5590 5592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5592 : Holds checkMinor 5592 5594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5594 : Holds checkMinor 5594 5596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5596 : Holds checkMinor 5596 5598 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5598 : Holds checkMinor 5598 5600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5600 : Holds checkMinor 5600 5602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5602 : Holds checkMinor 5602 5604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5604 : Holds checkMinor 5604 5606 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5574 : Holds checkMinor 5574 5606 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5574 sectionMinor5576) (Holds.concat sectionMinor5578 sectionMinor5580)) (Holds.concat (Holds.concat sectionMinor5582 sectionMinor5584) (Holds.concat sectionMinor5586 sectionMinor5588))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5590 sectionMinor5592) (Holds.concat sectionMinor5594 sectionMinor5596)) (Holds.concat (Holds.concat sectionMinor5598 sectionMinor5600) (Holds.concat sectionMinor5602 sectionMinor5604))))

end Sic4.Anchor.Replay.Roots
