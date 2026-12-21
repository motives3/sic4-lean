import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6566 : Holds checkMinor 6566 6568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6568 : Holds checkMinor 6568 6570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6570 : Holds checkMinor 6570 6572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6572 : Holds checkMinor 6572 6574 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6574 : Holds checkMinor 6574 6576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6576 : Holds checkMinor 6576 6578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6578 : Holds checkMinor 6578 6580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6580 : Holds checkMinor 6580 6582 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6582 : Holds checkMinor 6582 6584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6584 : Holds checkMinor 6584 6586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6586 : Holds checkMinor 6586 6588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6588 : Holds checkMinor 6588 6590 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6590 : Holds checkMinor 6590 6592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6592 : Holds checkMinor 6592 6594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6594 : Holds checkMinor 6594 6596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6596 : Holds checkMinor 6596 6598 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6566 : Holds checkMinor 6566 6598 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6566 sectionMinor6568) (Holds.concat sectionMinor6570 sectionMinor6572)) (Holds.concat (Holds.concat sectionMinor6574 sectionMinor6576) (Holds.concat sectionMinor6578 sectionMinor6580))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6582 sectionMinor6584) (Holds.concat sectionMinor6586 sectionMinor6588)) (Holds.concat (Holds.concat sectionMinor6590 sectionMinor6592) (Holds.concat sectionMinor6594 sectionMinor6596))))

end Sic4.Anchor.Replay.Roots
