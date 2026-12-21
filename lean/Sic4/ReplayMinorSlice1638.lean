import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1638 : Holds checkMinor 1638 1640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1640 : Holds checkMinor 1640 1642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1642 : Holds checkMinor 1642 1644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1644 : Holds checkMinor 1644 1646 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1646 : Holds checkMinor 1646 1648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1648 : Holds checkMinor 1648 1650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1650 : Holds checkMinor 1650 1652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1652 : Holds checkMinor 1652 1654 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1654 : Holds checkMinor 1654 1656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1656 : Holds checkMinor 1656 1658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1658 : Holds checkMinor 1658 1660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1660 : Holds checkMinor 1660 1662 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1662 : Holds checkMinor 1662 1664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1664 : Holds checkMinor 1664 1666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1666 : Holds checkMinor 1666 1668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1668 : Holds checkMinor 1668 1670 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1638 : Holds checkMinor 1638 1670 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1638 sectionMinor1640) (Holds.concat sectionMinor1642 sectionMinor1644)) (Holds.concat (Holds.concat sectionMinor1646 sectionMinor1648) (Holds.concat sectionMinor1650 sectionMinor1652))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1654 sectionMinor1656) (Holds.concat sectionMinor1658 sectionMinor1660)) (Holds.concat (Holds.concat sectionMinor1662 sectionMinor1664) (Holds.concat sectionMinor1666 sectionMinor1668))))

end Sic4.Anchor.Replay.Roots
