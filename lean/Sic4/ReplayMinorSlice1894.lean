import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1894 : Holds checkMinor 1894 1896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1896 : Holds checkMinor 1896 1898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1898 : Holds checkMinor 1898 1900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1900 : Holds checkMinor 1900 1902 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1902 : Holds checkMinor 1902 1904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1904 : Holds checkMinor 1904 1906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1906 : Holds checkMinor 1906 1908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1908 : Holds checkMinor 1908 1910 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1910 : Holds checkMinor 1910 1912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1912 : Holds checkMinor 1912 1914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1914 : Holds checkMinor 1914 1916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1916 : Holds checkMinor 1916 1918 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1918 : Holds checkMinor 1918 1920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1920 : Holds checkMinor 1920 1922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1922 : Holds checkMinor 1922 1924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1924 : Holds checkMinor 1924 1926 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1894 : Holds checkMinor 1894 1926 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1894 sectionMinor1896) (Holds.concat sectionMinor1898 sectionMinor1900)) (Holds.concat (Holds.concat sectionMinor1902 sectionMinor1904) (Holds.concat sectionMinor1906 sectionMinor1908))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1910 sectionMinor1912) (Holds.concat sectionMinor1914 sectionMinor1916)) (Holds.concat (Holds.concat sectionMinor1918 sectionMinor1920) (Holds.concat sectionMinor1922 sectionMinor1924))))

end Sic4.Anchor.Replay.Roots
