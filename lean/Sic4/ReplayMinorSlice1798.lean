import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1798 : Holds checkMinor 1798 1800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1800 : Holds checkMinor 1800 1802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1802 : Holds checkMinor 1802 1804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1804 : Holds checkMinor 1804 1806 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1806 : Holds checkMinor 1806 1808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1808 : Holds checkMinor 1808 1810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1810 : Holds checkMinor 1810 1812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1812 : Holds checkMinor 1812 1814 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1814 : Holds checkMinor 1814 1816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1816 : Holds checkMinor 1816 1818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1818 : Holds checkMinor 1818 1820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1820 : Holds checkMinor 1820 1822 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1822 : Holds checkMinor 1822 1824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1824 : Holds checkMinor 1824 1826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1826 : Holds checkMinor 1826 1828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1828 : Holds checkMinor 1828 1830 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1798 : Holds checkMinor 1798 1830 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1798 sectionMinor1800) (Holds.concat sectionMinor1802 sectionMinor1804)) (Holds.concat (Holds.concat sectionMinor1806 sectionMinor1808) (Holds.concat sectionMinor1810 sectionMinor1812))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1814 sectionMinor1816) (Holds.concat sectionMinor1818 sectionMinor1820)) (Holds.concat (Holds.concat sectionMinor1822 sectionMinor1824) (Holds.concat sectionMinor1826 sectionMinor1828))))

end Sic4.Anchor.Replay.Roots
