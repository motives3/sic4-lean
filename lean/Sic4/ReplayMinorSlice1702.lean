import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1702 : Holds checkMinor 1702 1704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1704 : Holds checkMinor 1704 1706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1706 : Holds checkMinor 1706 1708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1708 : Holds checkMinor 1708 1710 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1710 : Holds checkMinor 1710 1712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1712 : Holds checkMinor 1712 1714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1714 : Holds checkMinor 1714 1716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1716 : Holds checkMinor 1716 1718 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1718 : Holds checkMinor 1718 1720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1720 : Holds checkMinor 1720 1722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1722 : Holds checkMinor 1722 1724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1724 : Holds checkMinor 1724 1726 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1726 : Holds checkMinor 1726 1728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1728 : Holds checkMinor 1728 1730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1730 : Holds checkMinor 1730 1732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1732 : Holds checkMinor 1732 1734 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1702 : Holds checkMinor 1702 1734 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1702 sectionMinor1704) (Holds.concat sectionMinor1706 sectionMinor1708)) (Holds.concat (Holds.concat sectionMinor1710 sectionMinor1712) (Holds.concat sectionMinor1714 sectionMinor1716))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1718 sectionMinor1720) (Holds.concat sectionMinor1722 sectionMinor1724)) (Holds.concat (Holds.concat sectionMinor1726 sectionMinor1728) (Holds.concat sectionMinor1730 sectionMinor1732))))

end Sic4.Anchor.Replay.Roots
