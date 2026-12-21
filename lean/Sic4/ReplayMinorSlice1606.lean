import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1606 : Holds checkMinor 1606 1608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1608 : Holds checkMinor 1608 1610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1610 : Holds checkMinor 1610 1612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1612 : Holds checkMinor 1612 1614 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1614 : Holds checkMinor 1614 1616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1616 : Holds checkMinor 1616 1618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1618 : Holds checkMinor 1618 1620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1620 : Holds checkMinor 1620 1622 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1622 : Holds checkMinor 1622 1624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1624 : Holds checkMinor 1624 1626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1626 : Holds checkMinor 1626 1628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1628 : Holds checkMinor 1628 1630 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1630 : Holds checkMinor 1630 1632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1632 : Holds checkMinor 1632 1634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1634 : Holds checkMinor 1634 1636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1636 : Holds checkMinor 1636 1638 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1606 : Holds checkMinor 1606 1638 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1606 sectionMinor1608) (Holds.concat sectionMinor1610 sectionMinor1612)) (Holds.concat (Holds.concat sectionMinor1614 sectionMinor1616) (Holds.concat sectionMinor1618 sectionMinor1620))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1622 sectionMinor1624) (Holds.concat sectionMinor1626 sectionMinor1628)) (Holds.concat (Holds.concat sectionMinor1630 sectionMinor1632) (Holds.concat sectionMinor1634 sectionMinor1636))))

end Sic4.Anchor.Replay.Roots
