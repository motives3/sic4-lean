import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1734 : Holds checkMinor 1734 1736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1736 : Holds checkMinor 1736 1738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1738 : Holds checkMinor 1738 1740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1740 : Holds checkMinor 1740 1742 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1742 : Holds checkMinor 1742 1744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1744 : Holds checkMinor 1744 1746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1746 : Holds checkMinor 1746 1748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1748 : Holds checkMinor 1748 1750 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1750 : Holds checkMinor 1750 1752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1752 : Holds checkMinor 1752 1754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1754 : Holds checkMinor 1754 1756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1756 : Holds checkMinor 1756 1758 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1758 : Holds checkMinor 1758 1760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1760 : Holds checkMinor 1760 1762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1762 : Holds checkMinor 1762 1764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1764 : Holds checkMinor 1764 1766 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1734 : Holds checkMinor 1734 1766 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1734 sectionMinor1736) (Holds.concat sectionMinor1738 sectionMinor1740)) (Holds.concat (Holds.concat sectionMinor1742 sectionMinor1744) (Holds.concat sectionMinor1746 sectionMinor1748))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1750 sectionMinor1752) (Holds.concat sectionMinor1754 sectionMinor1756)) (Holds.concat (Holds.concat sectionMinor1758 sectionMinor1760) (Holds.concat sectionMinor1762 sectionMinor1764))))

end Sic4.Anchor.Replay.Roots
