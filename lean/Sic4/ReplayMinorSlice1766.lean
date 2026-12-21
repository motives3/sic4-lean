import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1766 : Holds checkMinor 1766 1768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1768 : Holds checkMinor 1768 1770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1770 : Holds checkMinor 1770 1772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1772 : Holds checkMinor 1772 1774 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1774 : Holds checkMinor 1774 1776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1776 : Holds checkMinor 1776 1778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1778 : Holds checkMinor 1778 1780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1780 : Holds checkMinor 1780 1782 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1782 : Holds checkMinor 1782 1784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1784 : Holds checkMinor 1784 1786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1786 : Holds checkMinor 1786 1788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1788 : Holds checkMinor 1788 1790 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1790 : Holds checkMinor 1790 1792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1792 : Holds checkMinor 1792 1794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1794 : Holds checkMinor 1794 1796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1796 : Holds checkMinor 1796 1798 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1766 : Holds checkMinor 1766 1798 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1766 sectionMinor1768) (Holds.concat sectionMinor1770 sectionMinor1772)) (Holds.concat (Holds.concat sectionMinor1774 sectionMinor1776) (Holds.concat sectionMinor1778 sectionMinor1780))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1782 sectionMinor1784) (Holds.concat sectionMinor1786 sectionMinor1788)) (Holds.concat (Holds.concat sectionMinor1790 sectionMinor1792) (Holds.concat sectionMinor1794 sectionMinor1796))))

end Sic4.Anchor.Replay.Roots
