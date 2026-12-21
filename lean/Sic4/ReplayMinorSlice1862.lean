import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1862 : Holds checkMinor 1862 1864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1864 : Holds checkMinor 1864 1866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1866 : Holds checkMinor 1866 1868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1868 : Holds checkMinor 1868 1870 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1870 : Holds checkMinor 1870 1872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1872 : Holds checkMinor 1872 1874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1874 : Holds checkMinor 1874 1876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1876 : Holds checkMinor 1876 1878 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1878 : Holds checkMinor 1878 1880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1880 : Holds checkMinor 1880 1882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1882 : Holds checkMinor 1882 1884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1884 : Holds checkMinor 1884 1886 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1886 : Holds checkMinor 1886 1888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1888 : Holds checkMinor 1888 1890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1890 : Holds checkMinor 1890 1892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1892 : Holds checkMinor 1892 1894 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1862 : Holds checkMinor 1862 1894 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1862 sectionMinor1864) (Holds.concat sectionMinor1866 sectionMinor1868)) (Holds.concat (Holds.concat sectionMinor1870 sectionMinor1872) (Holds.concat sectionMinor1874 sectionMinor1876))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1878 sectionMinor1880) (Holds.concat sectionMinor1882 sectionMinor1884)) (Holds.concat (Holds.concat sectionMinor1886 sectionMinor1888) (Holds.concat sectionMinor1890 sectionMinor1892))))

end Sic4.Anchor.Replay.Roots
