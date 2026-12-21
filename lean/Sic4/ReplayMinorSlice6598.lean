import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6598 : Holds checkMinor 6598 6600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6600 : Holds checkMinor 6600 6602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6602 : Holds checkMinor 6602 6604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6604 : Holds checkMinor 6604 6606 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6606 : Holds checkMinor 6606 6608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6608 : Holds checkMinor 6608 6610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6610 : Holds checkMinor 6610 6612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6612 : Holds checkMinor 6612 6614 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6614 : Holds checkMinor 6614 6616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6616 : Holds checkMinor 6616 6618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6618 : Holds checkMinor 6618 6620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6620 : Holds checkMinor 6620 6622 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6622 : Holds checkMinor 6622 6624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6624 : Holds checkMinor 6624 6626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6626 : Holds checkMinor 6626 6628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6628 : Holds checkMinor 6628 6630 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6598 : Holds checkMinor 6598 6630 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6598 sectionMinor6600) (Holds.concat sectionMinor6602 sectionMinor6604)) (Holds.concat (Holds.concat sectionMinor6606 sectionMinor6608) (Holds.concat sectionMinor6610 sectionMinor6612))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6614 sectionMinor6616) (Holds.concat sectionMinor6618 sectionMinor6620)) (Holds.concat (Holds.concat sectionMinor6622 sectionMinor6624) (Holds.concat sectionMinor6626 sectionMinor6628))))

end Sic4.Anchor.Replay.Roots
