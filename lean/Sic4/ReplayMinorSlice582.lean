import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor582 : Holds checkMinor 582 584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor584 : Holds checkMinor 584 586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor586 : Holds checkMinor 586 588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor588 : Holds checkMinor 588 590 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor590 : Holds checkMinor 590 592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor592 : Holds checkMinor 592 594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor594 : Holds checkMinor 594 596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor596 : Holds checkMinor 596 598 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor598 : Holds checkMinor 598 600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor600 : Holds checkMinor 600 602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor602 : Holds checkMinor 602 604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor604 : Holds checkMinor 604 606 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor606 : Holds checkMinor 606 608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor608 : Holds checkMinor 608 610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor610 : Holds checkMinor 610 612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor612 : Holds checkMinor 612 614 :=
  Span.holds (by decide +kernel)

theorem rangeMinor582 : Holds checkMinor 582 614 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor582 sectionMinor584) (Holds.concat sectionMinor586 sectionMinor588)) (Holds.concat (Holds.concat sectionMinor590 sectionMinor592) (Holds.concat sectionMinor594 sectionMinor596))) (Holds.concat (Holds.concat (Holds.concat sectionMinor598 sectionMinor600) (Holds.concat sectionMinor602 sectionMinor604)) (Holds.concat (Holds.concat sectionMinor606 sectionMinor608) (Holds.concat sectionMinor610 sectionMinor612))))

end Sic4.Anchor.Replay.Roots
