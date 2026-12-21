import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1830 : Holds checkMinor 1830 1832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1832 : Holds checkMinor 1832 1834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1834 : Holds checkMinor 1834 1836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1836 : Holds checkMinor 1836 1838 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1838 : Holds checkMinor 1838 1840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1840 : Holds checkMinor 1840 1842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1842 : Holds checkMinor 1842 1844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1844 : Holds checkMinor 1844 1846 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1846 : Holds checkMinor 1846 1848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1848 : Holds checkMinor 1848 1850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1850 : Holds checkMinor 1850 1852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1852 : Holds checkMinor 1852 1854 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1854 : Holds checkMinor 1854 1856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1856 : Holds checkMinor 1856 1858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1858 : Holds checkMinor 1858 1860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1860 : Holds checkMinor 1860 1862 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1830 : Holds checkMinor 1830 1862 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1830 sectionMinor1832) (Holds.concat sectionMinor1834 sectionMinor1836)) (Holds.concat (Holds.concat sectionMinor1838 sectionMinor1840) (Holds.concat sectionMinor1842 sectionMinor1844))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1846 sectionMinor1848) (Holds.concat sectionMinor1850 sectionMinor1852)) (Holds.concat (Holds.concat sectionMinor1854 sectionMinor1856) (Holds.concat sectionMinor1858 sectionMinor1860))))

end Sic4.Anchor.Replay.Roots
